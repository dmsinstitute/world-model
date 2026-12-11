import testcache  # noqa: F401  (keeps the checker's cache out of ~/.cache)
import json
import shutil
import tempfile
import unittest
from pathlib import Path

from wmfs import Checker, canonical, record_id

T0, T1, T2 = "2026-01-01T00:00:00Z", "2026-01-02T00:00:00Z", "2026-01-03T00:00:00Z"


def finish(record):
    record["id"] = record_id(record)
    return record


def base(kind, text, author="a", at=T1, owner="a"):
    return {"kind": kind, "owner": owner, "author": author, "at": at, "form": "informal", "text": text}


def definition(term="w", text="w means w.", author="a", owner="a", supersedes=None):
    return finish({**base("definition", text, author, owner=owner), "term": term, "subkind": "word", "slots": [], "supersedes": supersedes})


def observation(text="saw", measured=None, agreement=None, author="a", at=T1, link=None):
    return finish({**base("observation", text, author, at), "link": link, "link_sha256": None, "measured": measured, "agreement": agreement})


def hypothesis(text="H.", premises=(), prediction=None, evidence=None, at=T1):
    return finish({**base("hypothesis", text, at=at), "from": list(premises), "checked": None, "prediction": prediction, "evidence": evidence})


def amount(value="5"):
    return {"quantity": "v", "value": value, "unit": "V"}


def predicted(low="1", high="10"):
    return {"quantity": "v", "min": low, "max": high, "unit": "V"}


def link(obs, target, relation="supports", method="judged"):
    return {"observation": obs["id"], "hypothesis": target["id"], "relation": relation, "method": method}


class Base(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.tmp)

    def build(self, name="wm", definitions=(), hypotheses=(), observations=(), archived=(), archive=()):
        folder = Path(tempfile.mkdtemp(dir=self.tmp)) / name
        (folder / "definitions").mkdir(parents=True)
        (folder / "wmfs.json").write_text(json.dumps({"format": "0.1", "name": "t", "owner": "a"}))
        write = lambda path, rows: path.write_text("".join(canonical(r).decode() + "\n" for r in rows))
        write(folder / "definitions" / "d.jsonl", definitions)
        write(folder / "hypotheses.jsonl", hypotheses)
        write(folder / "observations.jsonl", observations)
        (folder / "archived-ids.txt").write_text("".join(i + "\n" for i in archived))
        if archive:
            (folder / "archive").mkdir()
            write(folder / "archive" / "old.jsonl", archive)
        return folder

    def run_on(self, *args, previous=None, **kwargs):
        checker = Checker(self.build(*args, **kwargs), previous)
        return checker, checker.run()

    def codes(self, **kwargs):
        checker, _ = self.run_on(**kwargs)
        return {error["code"] for error in checker.errors}


class Rejections(Base):
    def test_valid_empty(self):
        self.assertEqual(self.codes(), set())

    def test_missing_manifest(self):
        folder = self.build()
        (folder / "wmfs.json").unlink()
        checker = Checker(folder)
        self.assertIsNone(checker.run())
        self.assertEqual(checker.errors[0]["code"], "E_FILE")

    def test_wrong_file(self):
        self.assertEqual(self.codes(hypotheses=[observation()]), {"E_FILE"})

    def test_bad_json(self):
        folder = self.build()
        (folder / "hypotheses.jsonl").write_text("{nope\n")
        checker = Checker(folder)
        checker.run()
        self.assertEqual(checker.errors[0]["code"], "E_JSON")

    def test_float_rejected(self):
        record = observation()
        record["measured"] = {"quantity": "v", "value": 1.5, "unit": "V"}
        self.assertEqual(self.codes(observations=[record]), {"E_JSON"})

    def test_extra_field(self):
        record = hypothesis()
        record["trust"] = 1
        self.assertEqual(self.codes(hypotheses=[record]), {"E_FIELDS"})

    def test_missing_field(self):
        record = hypothesis()
        del record["checked"]
        self.assertEqual(self.codes(hypotheses=[record]), {"E_FIELDS"})

    def test_bad_value(self):
        self.assertEqual(self.codes(hypotheses=[finish({**hypothesis(), "form": "vague"})]), {"E_VALUE"})

    def test_tampered_id(self):
        record = hypothesis()
        record["text"] = "changed"
        self.assertEqual(self.codes(hypotheses=[record]), {"E_ID"})

    def test_duplicate(self):
        record = hypothesis()
        self.assertEqual(self.codes(hypotheses=[record, record]), {"E_DUPLICATE"})

    def test_foreign_owner(self):
        self.assertEqual(self.codes(hypotheses=[finish({**hypothesis(), "owner": "b"})]), {"E_OWNER"})

    def test_imported_definition_keeps_owner(self):
        self.assertEqual(self.codes(definitions=[definition(owner="b", author="b")]), set())

    def test_missing_premise(self):
        self.assertEqual(self.codes(hypotheses=[hypothesis(premises=["sha256:" + "0" * 64])]), {"E_PREMISE"})

    def test_bad_reference(self):
        self.assertEqual(self.codes(hypotheses=[hypothesis("See sha256:" + "0" * 64 + ".")]), {"E_REFERENCE"})

    def test_supersedes_other_term(self):
        old = definition("x")
        self.assertEqual(self.codes(definitions=[old, definition("y", supersedes=old["id"])]), {"E_SUPERSEDES"})

    def test_evidence_not_in_from(self):
        obs, target = observation(), hypothesis()
        record = hypothesis("L.", evidence=link(obs, target))
        self.assertEqual(self.codes(observations=[obs], hypotheses=[target, record]), {"E_EVIDENCE"})

    def test_evidence_cannot_target_definition(self):
        obs, target = observation(), definition()
        record = hypothesis("L.", [obs["id"]], evidence=link(obs, target))
        self.assertEqual(self.codes(observations=[obs], definitions=[target], hypotheses=[record]), {"E_EVIDENCE"})

    def computed(self, value, relation, prediction=None):
        obs = observation(measured=amount(value))
        target = hypothesis(prediction=prediction or predicted())
        record = hypothesis("L.", [obs["id"]], evidence=link(obs, target, relation, "computed"))
        return self.codes(observations=[obs], hypotheses=[target, record])

    def test_computed_matches(self):
        self.assertEqual(self.computed("5", "supports"), set())
        self.assertEqual(self.computed("11", "contradicts"), set())
        self.assertEqual(self.computed("10", "supports"), set())

    def test_computed_mismatch(self):
        self.assertEqual(self.computed("11", "supports"), {"E_COMPUTED"})

    def test_computed_open_ended(self):
        self.assertEqual(self.computed("99", "supports", predicted(high=None)), set())

    def test_computed_needs_prediction(self):
        obs = observation(measured=amount())
        target = hypothesis()
        record = hypothesis("L.", [obs["id"]], evidence=link(obs, target, method="computed"))
        self.assertEqual(self.codes(observations=[obs], hypotheses=[target, record]), {"E_COMPUTED"})

    def test_agreement_unknown(self):
        record = observation(agreement={"action": "agree", "definition": "sha256:" + "0" * 64})
        self.assertEqual(self.codes(observations=[record]), {"E_AGREEMENT"})

    def test_agreement_cannot_be_archived(self):
        target = definition()
        record = observation(agreement={"action": "agree", "definition": target["id"]})
        self.assertEqual(self.codes(definitions=[target], archived=[record["id"]], archive=[record]), {"E_AGREEMENT"})

    def test_active_and_archived(self):
        obs = observation()
        self.assertEqual(self.codes(observations=[obs], archived=[obs["id"]]), {"E_ARCHIVE"})

    def test_unlisted_archive_record(self):
        self.assertEqual(self.codes(archive=[observation()]), {"E_ARCHIVE"})

    def test_fel_needs_a_verifier(self):
        self.assertEqual(self.codes(hypotheses=[finish({**hypothesis(), "form": "fel"})]), {"E_FEL"})


class Status(Base):
    def test_supersede_hypothesis(self):
        old = hypothesis("A.")
        new = finish({**hypothesis("A, refined."), "supersedes": old["id"]})
        checker, report = self.run_on(hypotheses=[old, new])
        self.assertIsNotNone(report, checker.errors)

    def test_supersede_must_name_hypothesis(self):
        target = definition()
        new = finish({**hypothesis("B."), "supersedes": target["id"]})
        self.assertEqual(self.codes(definitions=[target], hypotheses=[new]), {"E_SUPERSEDES"})

    def test_retract_and_archive(self):
        old, other = hypothesis("A."), hypothesis("C.")
        new = finish({**hypothesis("Rejected."), "retracts": [old["id"]], "archives": [other["id"]]})
        checker, report = self.run_on(hypotheses=[old, other, new])
        self.assertIsNotNone(report, checker.errors)

    def test_cannot_retract_observation(self):
        obs = observation()
        new = finish({**hypothesis("Rejected."), "retracts": [obs["id"]]})
        self.assertEqual(self.codes(observations=[obs], hypotheses=[new]), {"E_STATUS"})

    def test_status_list_must_not_be_empty(self):
        self.assertEqual(self.codes(hypotheses=[finish({**hypothesis(), "retracts": []})]), {"E_VALUE"})


class History(Base):
    def test_append_accepted(self):
        first, second = hypothesis("A."), hypothesis("B.")
        earlier = self.build("old", hypotheses=[first])
        checker, report = self.run_on(hypotheses=[first, second], previous=earlier)
        self.assertIsNotNone(report, checker.errors)

    def test_edit_rejected(self):
        earlier = self.build("old", hypotheses=[hypothesis("A.")])
        checker, report = self.run_on(hypotheses=[hypothesis("B.")], previous=earlier)
        self.assertIsNone(report)
        self.assertEqual(checker.errors[0]["code"], "E_HISTORY")

    def test_archiving_is_not_vanishing(self):
        obs = observation()
        earlier = self.build("old", observations=[obs])
        checker, report = self.run_on(archived=[obs["id"]], previous=earlier)
        self.assertIsNotNone(report, checker.errors)

    def test_vanished_observation_rejected(self):
        earlier = self.build("old", observations=[observation()])
        checker, report = self.run_on(previous=earlier)
        self.assertIsNone(report)
        self.assertEqual(checker.errors[0]["code"], "E_HISTORY")


class Distance(Base):
    def distances(self, **kwargs):
        checker, report = self.run_on(**kwargs)
        self.assertIsNotNone(report, checker.errors)
        return checker.distances()[1], report

    def test_chain_takes_farthest_premise(self):
        obs = observation()
        a = hypothesis("A.", [obs["id"]])
        b = hypothesis("B.", [a["id"]])
        c = hypothesis("C.", [obs["id"], b["id"]])
        found, _ = self.distances(observations=[obs], hypotheses=[a, b, c])
        self.assertEqual(found, {"A.": 1, "B.": 2, "C.": 3})

    def test_claim_takes_nearest_derivation(self):
        obs = observation()
        a = hypothesis("A.", [obs["id"]])
        b = hypothesis("B.", [a["id"]])
        far = hypothesis("C.", [b["id"]])
        near = hypothesis("C.", [obs["id"]], at=T2)
        found, report = self.distances(observations=[obs], hypotheses=[a, b, far, near])
        self.assertEqual(found["C."], 1)
        self.assertEqual(report["claims"], 3)

    def test_definitions_are_skipped(self):
        word, obs = definition(), observation()
        grounded = hypothesis("A.", [word["id"], obs["id"]])
        only_word = hypothesis("B.", [word["id"]])
        found, report = self.distances(definitions=[word], observations=[obs], hypotheses=[grounded, only_word])
        self.assertEqual(found, {"A.": 1})
        self.assertEqual(report["claims_with_no_distance"], 1)

    def test_ungrounded_premise_gives_none(self):
        obs = observation()
        guess = hypothesis("G.")
        mixed = hypothesis("M.", [obs["id"], guess["id"]])
        found, _ = self.distances(observations=[obs], hypotheses=[guess, mixed])
        self.assertEqual(found, {})

    def test_archived_observation_keeps_distance(self):
        obs = observation()
        found, report = self.distances(archived=[obs["id"]], hypotheses=[hypothesis("A.", [obs["id"]])])
        self.assertEqual(found, {"A.": 1})
        self.assertEqual(report["observations_archived"], 1)

    def test_circular_claims_stay_ungrounded(self):
        a0 = hypothesis("A.")
        b = hypothesis("B.", [a0["id"]])
        a1 = hypothesis("A.", [b["id"]], at=T2)
        found, _ = self.distances(hypotheses=[a0, b, a1])
        self.assertEqual(found, {})

    def test_circular_claims_ground_through_other_derivation(self):
        obs = observation()
        a0 = hypothesis("A.")
        b = hypothesis("B.", [a0["id"]])
        a1 = hypothesis("A.", [b["id"]], at=T2)
        a2 = hypothesis("A.", [obs["id"]], at=T2)
        found, _ = self.distances(observations=[obs], hypotheses=[a0, b, a1, a2])
        self.assertEqual(found, {"A.": 1, "B.": 2})


class Reports(Base):
    def test_author_proposal_needs_owner_agreement(self):
        word = definition(author="llm")
        _, report = self.run_on(definitions=[word])
        self.assertEqual(report["proposed_definitions"], 1)

    def agreed(self, name, actions, author="a"):
        word = definition(author="llm")
        rows = [
            observation(f"{i}", agreement={"action": action, "definition": word["id"]}, author=author, at=stamp)
            for i, (action, stamp) in enumerate(actions)
        ]
        _, report = self.run_on(name, definitions=[word], observations=rows)
        return report["proposed_definitions"]

    def test_owner_agreement_adopts(self):
        self.assertEqual(self.agreed("x", [("agree", T1)]), 0)

    def test_latest_agreement_wins(self):
        self.assertEqual(self.agreed("x", [("agree", T1), ("withdraw", T2)]), 1)

    def test_other_author_cannot_adopt(self):
        self.assertEqual(self.agreed("x", [("agree", T1)], author="llm"), 1)

    def test_postdiction_reported(self):
        obs = observation(measured=amount(), at=T0)
        target = hypothesis(prediction=predicted(), at=T2)
        record = hypothesis("L.", [obs["id"]], evidence=link(obs, target, method="computed"), at=T2)
        _, report = self.run_on(observations=[obs], hypotheses=[target, record])
        self.assertEqual(report["predictions_recorded_after_scoring_observation"], 1)

    def test_archived_computed_not_recomputable(self):
        obs = observation(measured=amount())
        target = hypothesis(prediction=predicted())
        record = hypothesis("L.", [obs["id"]], evidence=link(obs, target, method="computed"))
        checker, report = self.run_on(archived=[obs["id"]], hypotheses=[target, record])
        self.assertIsNotNone(report, checker.errors)
        self.assertEqual(report["computed_links_not_recomputable"], 1)

    def test_link_without_hash_reported(self):
        _, report = self.run_on(observations=[observation(link="https://example.com")])
        self.assertEqual(report["links_without_hash"], 1)


class Hashing(unittest.TestCase):
    def test_key_order_does_not_change_id(self):
        self.assertEqual(record_id({"a": 1, "b": "é"}), record_id({"b": "é", "a": 1}))

    def test_id_is_excluded(self):
        self.assertEqual(record_id({"a": 1}), record_id({"a": 1, "id": "x"}))

    def test_utf8_left_unescaped(self):
        self.assertEqual(canonical({"a": "é"}), '{"a":"é"}'.encode("utf-8"))


def assumption(term="quasi_static", text="Fields are treated as quasi-static.", regime=None):
    record = {**base("definition", text), "term": term, "subkind": "assumption", "slots": [], "supersedes": None}
    if regime is not None:
        record["regime"] = regime
    return finish(record)


def measured_obs(value="5", uncertainty=None, conditions=None, text="read v"):
    m = amount(value)
    if uncertainty is not None:
        m["uncertainty"] = uncertainty
    record = {**base("observation", text), "link": None, "link_sha256": None, "measured": m, "agreement": None}
    if conditions is not None:
        record["conditions"] = conditions
    return finish(record)


class Seam(Base):
    """Leaves declare what they are: uncertainty and conditions on observations, regimes on assumptions."""

    def test_uncertainty_and_conditions_accepted(self):
        self.assertEqual(self.codes(observations=[measured_obs(uncertainty="0.5", conditions="at 20 C")]), set())

    def test_bad_uncertainty_rejected(self):
        self.assertEqual(self.codes(observations=[measured_obs(uncertainty="-1")]), {"E_VALUE"})

    def test_regime_only_on_assumptions(self):
        word = definition()
        word["regime"] = [predicted()]
        self.assertEqual(self.codes(definitions=[finish(word)]), {"E_FIELDS"})

    def test_bad_regime_rejected(self):
        self.assertEqual(self.codes(definitions=[assumption(regime=[{"quantity": "v", "min": None, "max": None, "unit": "V"}])]), {"E_VALUE"})

    def test_uncertainty_across_prediction_end_must_be_judged(self):
        obs = measured_obs(value="10", uncertainty="1")
        target = hypothesis("v is between 1 and 10 V.", prediction=predicted())
        computed = hypothesis("supports", premises=[obs["id"]], evidence=link(obs, target, method="computed"))
        self.assertEqual(self.codes(observations=[obs], hypotheses=[target, computed]), {"E_COMPUTED"})
        judged = hypothesis("supports", premises=[obs["id"]], evidence=link(obs, target))
        self.assertEqual(self.codes(observations=[obs], hypotheses=[target, judged]), set())

    def test_uncertainty_inside_prediction_computes(self):
        obs = measured_obs(value="5", uncertainty="1")
        target = hypothesis("v is between 1 and 10 V.", prediction=predicted())
        computed = hypothesis("supports", premises=[obs["id"]], evidence=link(obs, target, method="computed"))
        self.assertEqual(self.codes(observations=[obs], hypotheses=[target, computed]), set())

    def test_conclusion_using_observation_outside_regime_is_reported(self):
        frame = assumption(regime=[predicted(high="3")])
        obs = measured_obs(value="5")
        claim = hypothesis("The field is uniform.", premises=[frame["id"], obs["id"]])
        checker, report = self.run_on(definitions=[frame], observations=[obs], hypotheses=[claim])
        self.assertEqual(checker.errors, [])
        self.assertEqual(report["conclusions_using_observations_outside_an_assumption_regime"], 1)
        self.assertEqual(checker.assumptions()["assumptions"][frame["id"]]["observations_outside_regime"], [obs["id"]])

    def test_inside_regime_not_reported(self):
        frame = assumption(regime=[predicted()])
        obs = measured_obs(value="5")
        claim = hypothesis("The field is uniform.", premises=[frame["id"], obs["id"]])
        _, report = self.run_on(definitions=[frame], observations=[obs], hypotheses=[claim])
        self.assertEqual(report["conclusions_using_observations_outside_an_assumption_regime"], 0)

    def test_leaves_sorts_a_claim_by_kind(self):
        axiom = finish({**base("definition", "Energy is conserved."), "term": "conservation", "subkind": "axiom", "slots": [], "supersedes": None})
        frame = assumption(regime=[predicted()])
        obs = measured_obs(value="5", uncertainty="0.1", conditions="lab bench")
        guess = hypothesis("Noise is Gaussian.")
        middle = hypothesis("Middle.", premises=[axiom["id"], obs["id"], guess["id"]])
        claim = hypothesis("Claim.", premises=[middle["id"], frame["id"]])
        checker, report = self.run_on(definitions=[axiom, frame], observations=[obs], hypotheses=[guess, middle, claim])
        found = checker.leaves(claim["id"])
        self.assertEqual([r["id"] for r in found["axioms"]], [axiom["id"]])
        self.assertEqual([r["id"] for r in found["assumptions"]], [frame["id"]])
        self.assertEqual(found["observations"][0]["conditions"], "lab bench")
        self.assertEqual([r["id"] for r in found["bare_hypotheses"]], [guess["id"]])
        self.assertEqual(sorted(r["id"] for r in found["bridges"]), sorted([middle["id"], claim["id"]]))
        self.assertEqual(report["hypotheses_resting_on_nothing"], 1)


if __name__ == "__main__":
    unittest.main()


class Caching(Base):
    """Nothing unchanged is checked twice, and anything new is still checked."""

    def setUp(self):
        super().setUp()
        obs = observation()
        self.folder = self.build(definitions=[definition()], observations=[obs], hypotheses=[hypothesis(premises=[obs["id"]])])

    def test_unchanged_lines_are_not_checked_again(self):
        from unittest.mock import patch
        self.assertIsNotNone(Checker(self.folder).run())
        with patch.object(Checker, "check_shape", side_effect=AssertionError("checked again")):
            self.assertIsNotNone(Checker(self.folder).run())

    def test_a_new_bad_line_is_still_rejected(self):
        self.assertIsNotNone(Checker(self.folder).run())
        with (self.folder / "hypotheses.jsonl").open("a") as handle:
            handle.write('{"kind": "hypothesis", "id": "sha256:' + "0" * 64 + '"}\n')
        checker = Checker(self.folder)
        self.assertIsNone(checker.run())
        self.assertTrue(any(e["code"] == "E_FIELDS" for e in checker.errors), checker.errors)


class Version02(Base):
    """Imports, agreeing to an import, releases and the commands added in format 0.2."""

    def build02(self, **kwargs):
        folder = self.build(**kwargs)
        (folder / "wmfs.json").write_text(json.dumps({"format": "0.2", "name": "t", "owner": "a"}))
        return folder

    def add_import(self, folder, name, records, digest=None):
        from wmfs import import_digest
        target = folder / "definitions" / "imported" / name
        target.mkdir(parents=True)
        (target / "d.jsonl").write_text("".join(canonical(r).decode() + "\n" for r in records))
        meta = json.loads((folder / "wmfs.json").read_text())
        meta.setdefault("imports", []).append({"name": name, "source": "elsewhere", "digest": digest or import_digest(r["id"] for r in records)})
        (folder / "wmfs.json").write_text(json.dumps(meta))

    def check(self, folder):
        checker = Checker(folder)
        return checker, checker.run(), {e["code"] for e in checker.errors}

    def test_import_keeps_owner_and_is_proposed(self):
        folder = self.build02()
        self.add_import(folder, "open", [definition(owner="b", author="b")])
        _, report, codes = self.check(folder)
        self.assertEqual(codes, set())
        self.assertEqual((report["imported_definitions"], report["proposed_definitions"], report["unadopted_imports"]), (1, 1, ["open"]))

    def test_own_definition_with_other_owner_rejected_in_02(self):
        self.assertEqual(self.check(self.build02(definitions=[definition(owner="b", author="b")]))[2], {"E_OWNER"})

    def test_import_digest_mismatch(self):
        folder = self.build02()
        self.add_import(folder, "open", [definition(owner="b", author="b")], digest="0" * 64)
        self.assertEqual(self.check(folder)[2], {"E_IMPORT"})

    def test_import_folder_not_listed(self):
        folder = self.build02()
        (folder / "definitions" / "imported" / "stray").mkdir(parents=True)
        (folder / "definitions" / "imported" / "stray" / "d.jsonl").write_text(canonical(definition(owner="b")).decode() + "\n")
        self.assertEqual(self.check(folder)[2], {"E_IMPORT"})

    def test_import_listed_but_missing(self):
        folder = self.build02()
        (folder / "wmfs.json").write_text(json.dumps({"format": "0.2", "name": "t", "owner": "a",
                                                      "imports": [{"name": "gone", "source": "x", "digest": "0" * 64}]}))
        self.assertEqual(self.check(folder)[2], {"E_IMPORT"})

    def test_imports_need_format_02(self):
        folder = self.build()
        (folder / "wmfs.json").write_text(json.dumps({"format": "0.1", "name": "t", "owner": "a", "imports": []}))
        self.assertEqual(self.check(folder)[2], {"E_FILE"})

    def test_imported_records_must_be_definitions(self):
        folder = self.build02()
        self.add_import(folder, "open", [observation()])
        self.assertIn("E_FILE", self.check(folder)[2])

    def test_same_record_through_two_imports(self):
        word = definition(owner="b", author="b")
        folder = self.build02()
        self.add_import(folder, "one", [word])
        self.add_import(folder, "two", [word])
        self.assertEqual(self.check(folder)[2], set())

    def test_import_duplicating_own_record(self):
        word = definition()
        folder = self.build02(definitions=[word])
        self.add_import(folder, "one", [word])
        self.assertEqual(self.check(folder)[2], {"E_DUPLICATE"})

    def test_agreeing_to_an_import_adopts_it_until_it_changes(self):
        from wmfs import import_digest
        word = definition(owner="b", author="b")
        digest = import_digest([word["id"]])
        agree = observation(agreement={"action": "agree", "import": "open", "digest": digest})
        folder = self.build02(observations=[agree])
        self.add_import(folder, "open", [word])
        _, report, codes = self.check(folder)
        self.assertEqual((codes, report["proposed_definitions"], report["unadopted_imports"]), (set(), 0, []))
        # A new version of the import needs a new agreement; the old one stays valid history.
        other = definition("x", "x means x.", owner="b", author="b")
        with (folder / "definitions" / "imported" / "open" / "d.jsonl").open("a") as handle:
            handle.write(canonical(other).decode() + "\n")
        meta = json.loads((folder / "wmfs.json").read_text())
        meta["imports"][0]["digest"] = import_digest([word["id"], other["id"]])
        (folder / "wmfs.json").write_text(json.dumps(meta))
        _, report, codes = self.check(folder)
        self.assertEqual((codes, report["proposed_definitions"], report["unadopted_imports"]), (set(), 2, ["open"]))

    def test_later_withdrawal_of_one_imported_definition_wins(self):
        from wmfs import import_digest
        word = definition(owner="b", author="b")
        agree = observation("1", agreement={"action": "agree", "import": "open", "digest": import_digest([word["id"]])}, at=T1)
        withdraw = observation("2", agreement={"action": "withdraw", "definition": word["id"]}, at=T2)
        folder = self.build02(observations=[agree, withdraw])
        self.add_import(folder, "open", [word])
        self.assertEqual(self.check(folder)[1]["proposed_definitions"], 1)

    def test_import_agreement_needs_listed_import(self):
        agree = observation(agreement={"action": "agree", "import": "nope", "digest": "0" * 64})
        self.assertEqual(self.check(self.build02(observations=[agree]))[2], {"E_AGREEMENT"})

    def test_release(self):
        claim = hypothesis()
        released = observation(text="released")
        released = finish({**{k: v for k, v in released.items() if k != "id"}, "release": {"hypothesis": claim["id"], "to": "b"}})
        _, report, codes = self.check(self.build02(hypotheses=[claim], observations=[released]))
        self.assertEqual((codes, report["released_hypotheses"]), (set(), 1))

    def test_release_rules(self):
        claim = hypothesis()
        body = {k: v for k, v in observation(text="r").items() if k != "id"}
        unknown = finish({**body, "release": {"hypothesis": "sha256:" + "1" * 64, "to": "b"}})
        foreign = finish({**body, "author": "c", "release": {"hypothesis": claim["id"], "to": "b"}})
        self.assertEqual(self.check(self.build02(hypotheses=[claim], observations=[unknown]))[2], {"E_RELEASE"})
        self.assertEqual(self.check(self.build02(hypotheses=[claim], observations=[foreign]))[2], {"E_RELEASE"})


class Commands(Base):
    """The command-line tools, run on real folders."""

    def run_cli(self, *argv):
        import contextlib
        import io
        from wmfs import main
        out = io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(io.StringIO()):
            code = main([str(a) for a in argv])
        return code, out.getvalue()

    def records_file(self, rows):
        path = self.tmp / f"rows{len(list(self.tmp.iterdir()))}.jsonl"
        path.write_text("".join(json.dumps(r) + "\n" for r in rows))
        return path

    def test_add_appends_without_adopting(self):
        folder = self.build()
        rows = [{"kind": "definition", "form": "informal", "term": "w", "text": "w means w.", "origin": "owner"},
                {"kind": "observation", "form": "informal", "text": "a said so."},
                {"kind": "hypothesis", "form": "informal", "text": "w is useful.", "from": ["#0", "#1"]}]
        code, _ = self.run_cli("add", folder, self.records_file(rows), "--author", "claude", "--file", "definitions/spec.jsonl")
        self.assertEqual(code, 0)
        checker = Checker(folder)
        report = checker.run()
        self.assertEqual((report["definitions"], report["proposed_definitions"], report["observations_active"]), (1, 1, 1))
        claim = next(r for r in checker.records.values() if r["kind"] == "hypothesis")
        self.assertEqual(len(claim["from"]), 2)
        self.assertTrue((folder / "definitions" / "spec.jsonl").is_file())

    def test_add_rejects_bad_batch_and_writes_nothing(self):
        folder = self.build()
        before = (folder / "hypotheses.jsonl").read_text()
        rows = [{"kind": "hypothesis", "form": "informal", "text": "H.", "from": ["sha256:" + "2" * 64]}]
        self.assertEqual(self.run_cli("add", folder, self.records_file(rows), "--author", "claude")[0], 1)
        self.assertEqual((folder / "hypotheses.jsonl").read_text(), before)

    def test_agree_adopts(self):
        word = definition(author="claude")
        folder = self.build(definitions=[word])
        self.assertEqual(self.run_cli("agree", folder, word["id"])[0], 0)
        self.assertEqual(Checker(folder).run()["proposed_definitions"], 0)
        self.assertEqual(self.run_cli("agree", folder, word["id"], "--withdraw")[0], 0)
        self.assertEqual(Checker(folder).run()["proposed_definitions"], 1)

    def test_import_command_and_agree_to_import(self):
        source = self.build("src", definitions=[definition("s", "s means s.")])
        (source / "wmfs.json").write_text(json.dumps({"format": "0.2", "name": "src", "owner": "a"}))
        target = self.build("dst")
        (target / "wmfs.json").write_text(json.dumps({"format": "0.2", "name": "dst", "owner": "z"}))
        self.assertEqual(self.run_cli("import", target, source, "--name", "src")[0], 0)
        report = Checker(target).run()
        self.assertEqual((report["imported_definitions"], report["unadopted_imports"]), (1, ["src"]))
        self.assertEqual(self.run_cli("agree", target, "--import", "src")[0], 0)
        self.assertEqual(Checker(target).run()["unadopted_imports"], [])
        # Importing again after the source grows extends the copy; the agreement must be renewed.
        with (source / "definitions" / "d.jsonl").open("a") as handle:
            handle.write(canonical(definition("t", "t means t.")).decode() + "\n")
        self.assertEqual(self.run_cli("import", target, source, "--name", "src")[0], 0)
        report = Checker(target).run()
        self.assertEqual((report["imported_definitions"], report["unadopted_imports"]), (2, ["src"]))

    def test_release_then_export(self):
        claim = hypothesis("Motors fail at 90 C.")
        folder = self.build(hypotheses=[claim])
        self.assertEqual(self.run_cli("export", folder, claim["id"], "--to", "b")[0], 1)
        self.assertEqual(self.run_cli("release", folder, claim["id"], "--to", "b")[0], 0)
        code, out = self.run_cli("export", folder, claim["id"], "--to", "b")
        exported = json.loads(out)
        self.assertEqual((code, exported["text"]), (0, "Motors fail at 90 C."))
        self.assertNotIn("from", exported)
        self.assertEqual(self.run_cli("export", folder, claim["id"], "--to", "c")[0], 1)

    def test_archive_command(self):
        seen = observation("seen")
        agreed_word = definition(author="claude")
        agreement = observation("ok", agreement={"action": "agree", "definition": agreed_word["id"]})
        claim = hypothesis(premises=[seen["id"]])
        folder = self.build(definitions=[agreed_word], observations=[seen, agreement], hypotheses=[claim])
        self.assertEqual(self.run_cli("archive", folder, agreement["id"])[0], 2)
        self.assertEqual(self.run_cli("archive", folder, seen["id"], "--into", "archive/old.jsonl")[0], 0)
        checker = Checker(folder)
        report = checker.run()
        self.assertEqual((checker.errors, report["observations_archived"], report["observations_active"]), ([], 1, 1))

    def test_evidence_and_independence(self):
        first, second = observation("one"), observation("two", at=T2)
        target = hypothesis("H.", premises=[first["id"]])
        support = hypothesis("one supports H.", premises=[first["id"]], evidence=link(first, target))
        against = hypothesis("two contradicts H.", premises=[second["id"]], evidence=link(second, target, "contradicts"))
        folder = self.build(observations=[first, second], hypotheses=[target, support, against])
        code, out = self.run_cli("evidence", folder, target["id"], "--json")
        relations = sorted(row["relation"] for row in json.loads(out)["evidence"])
        self.assertEqual((code, relations), (0, ["contradicts", "supports"]))
        self.assertTrue(json.loads(self.run_cli("independent", folder, target["id"], against["id"], "--json")[1])["independent"])
        self.assertFalse(json.loads(self.run_cli("independent", folder, target["id"], support["id"], "--json")[1])["independent"])
