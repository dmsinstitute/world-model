import testcache  # noqa: F401  (keeps the checker's cache out of ~/.cache)
import json
import shutil
import tempfile
import unittest
from pathlib import Path

import fel_lean
from gate import Gate
from wmfs import Checker, main

LEAN_READY = fel_lean.unready() is None
BATTERY = [
    {"kind": "definition", "term": "battery", "text": "A battery is a kind of object."},
    {"kind": "definition", "term": "lithium battery", "text": "A lithium battery is a kind of battery."},
    {"kind": "definition", "term": "battery_1", "text": "A lithium battery named battery_1."},
    {"kind": "definition", "term": "voltage_of", "text": "The voltage of a battery B is a voltage.",
     "slots": [{"name": "B", "type": "battery"}]},
    {"kind": "definition", "term": "safe", "text": "A battery B is safe means the voltage of B is at most 16.8 V.",
     "slots": [{"name": "B", "type": "battery"}]},
    {"kind": "observation", "text": "The voltage of battery_1 is 16.2 V plus or minus 0.1 V."},
    {"kind": "definition", "term": "low_frame", "subkind": "assumption", "text": "The voltage of battery_1 is at most 15 V."},
]


class InstalledCore(unittest.TestCase):
    def test_installed_dependency_revision_is_enforced(self):
        from types import SimpleNamespace
        from unittest.mock import patch
        with tempfile.TemporaryDirectory() as folder:
            project = Path(folder)
            manifest = {"version": "1.2.0", "packagesDir": ".lake/packages", "packages": [
                {"type": "git", "name": "mathlib", "rev": "expected", "inherited": False}]}
            (project / "lake-manifest.json").write_text(json.dumps(manifest))
            with patch.object(fel_lean.subprocess, "run", return_value=SimpleNamespace(returncode=0, stdout="wrong\n")):
                with self.assertRaisesRegex(RuntimeError, "differs from lake-manifest"):
                    fel_lean.installed_packages(project, 1)
            with patch.object(fel_lean.subprocess, "run", return_value=SimpleNamespace(returncode=0, stdout="expected\n")):
                entries = fel_lean.installed_packages(project, 1)["packages"]
            self.assertEqual(entries[0]["type"], "path")
            self.assertEqual(Path(entries[0]["dir"]), project / ".lake/packages/mathlib")
            self.assertEqual(json.loads((project / "lake-manifest.json").read_text()), manifest)

    def test_missing_and_stale_artifacts_require_explicit_build(self):
        import os
        with tempfile.TemporaryDirectory() as folder:
            project = Path(folder)
            source = project / "FEL.lean"
            source.write_text("import FEL.Core\n")
            self.assertIn("not built", fel_lean.core_problem(project))
            artifact = project / ".lake/build/lib/lean/FEL.olean"
            artifact.parent.mkdir(parents=True)
            artifact.write_bytes(b"test artifact")
            os.utime(source, ns=(100, 100))
            os.utime(artifact, ns=(200, 200))
            self.assertIsNone(fel_lean.core_problem(project))
            os.utime(source, ns=(300, 300))
            self.assertIn("source changed", fel_lean.core_problem(project))


class Folder(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.tmp)
        self.folder = self.tmp / "wm"
        (self.folder / "definitions").mkdir(parents=True)
        (self.folder / "wmfs.json").write_text(json.dumps({"format": "0.1", "name": "t", "owner": "a"}))
        for name in ("hypotheses.jsonl", "observations.jsonl", "archived-ids.txt"):
            (self.folder / name).write_text("")
        self.gate = Gate(self.folder)

    def adopt(self, proposals):
        records, problems = self.gate.add(proposals)
        self.assertEqual(problems, [])
        return records

    def checker(self):
        checker = Checker(self.folder)
        self.assertIsNotNone(checker.run(), checker.errors)
        return checker

    def find(self, checker, **fields):
        return next(i for i, r in checker.records.items() if all(r.get(k) == v for k, v in fields.items()))

    def world(self):
        return fel_lean.World(self.checker())


class Translation(Folder):
    def setUp(self):
        super().setUp()
        self.adopt(BATTERY)

    def test_literals_are_exact(self):
        from fractions import Fraction
        self.assertEqual(fel_lean.literal(Fraction(84, 5)), "(16.8 : ℝ)")
        self.assertEqual(fel_lean.literal(Fraction(18, 5)), "(3.6 : ℝ)")
        self.assertEqual(fel_lean.literal(Fraction(-5, 2)), "(-2.5 : ℝ)")
        self.assertEqual(fel_lean.literal(Fraction(1, 3)), "((1 : ℝ) / 3)")
        self.assertEqual(fel_lean.literal(Fraction(1, 200)), "(0.005 : ℝ)")

    def test_kinds_are_structures_and_subkinds_coerce(self):
        source = self.world().source
        self.assertRegex(source, r"structure LithiumBattery_\w+ extends Battery_\w+\nderiving Inhabited")
        self.assertRegex(source, r"opaque battery_1_\w+ : LithiumBattery_\w+")
        self.assertRegex(source, r"voltage_of_\w+ battery_1_\w+\.toBattery_\w+")

    def test_nothing_but_axioms_becomes_an_axiom(self):
        source = self.world().source
        self.assertNotIn("axiom", source)
        self.assertRegex(source, r"@\[fel_def\] def obs_\w+ : Prop := \(\(16\.1 : ℝ\) ≤")
        self.assertRegex(source, r"@\[fel_def\] def low_frame_\w+ : Prop :=")
        if not LEAN_READY:
            return
        self.adopt([{"kind": "definition", "term": "nonnegative", "subkind": "axiom",
                     "text": "Every battery B, the voltage of B is at least 0 V."}])
        self.assertRegex(self.world().source, r"axiom nonnegative_\w+ : \(∀ B : Battery_\w+, \(\(voltage_of_\w+ B\) ≥ \(0 : ℝ\)\)\)")

    def test_defined_word_and_logic(self):
        self.adopt([{"kind": "definition", "term": "rule", "subkind": "assumption",
                     "text": "Every battery B, if B is safe, then the voltage of B is between 0 V and the sum of 16 V and 0.8 V."}])
        source = self.world().source
        self.assertRegex(source, r"def safe_\w+ \(B : Battery_\w+\) : Prop := \(\(voltage_of_\w+ B\) ≤ \(16\.8 : ℝ\)\)")
        self.assertRegex(source, r"\(∀ B : Battery_\w+, \(\(safe_\w+ B\) → \(\(0 : ℝ\) ≤ \(voltage_of_\w+ B\) ∧ "
                                 r"\(voltage_of_\w+ B\) ≤ \(\(16 : ℝ\) \+ \(0\.8 : ℝ\)\)\)\)\)")

    def test_goal_takes_premises_as_hypotheses(self):
        checker = self.checker()
        obs = self.find(checker, kind="observation", form="fel")
        safe = self.find(checker, term="safe")
        self.adopt([{"kind": "hypothesis", "text": "battery_1 is safe.", "from": [obs, safe]}])
        checker = self.checker()
        claim = checker.records[self.find(checker, kind="hypothesis")]
        goal = fel_lean.World(checker).goal(claim)
        self.assertRegex(goal, rf"theorem proof_\w+ \(fel_{obs[7:19]} : obs_\w+\) : claim_\w+")
        self.assertNotIn(safe[7:19], goal)

    def test_goal_slice_keeps_dependencies_and_omits_unrelated_kinds(self):
        self.adopt([{"kind": "definition", "term": "unrelated", "text": "An unrelated is a kind of object."}])
        checker = self.checker()
        obs = self.find(checker, kind="observation", form="fel")
        self.adopt([{"kind": "hypothesis", "text": "battery_1 is safe.", "from": [obs]}])
        checker = self.checker()
        claim = self.find(checker, kind="hypothesis")
        world = fel_lean.World(checker, roots={claim})
        included = set(world.names)
        for term in ("battery", "lithium battery", "battery_1", "safe", "voltage_of"):
            self.assertIn(self.find(checker, term=term), included)
        self.assertIn(obs, included)
        self.assertNotIn(self.find(checker, term="unrelated"), included)
        self.assertNotIn(self.find(checker, term="low_frame"), included)
        self.assertIn(self.find(checker, term="unrelated"), fel_lean.World(checker).names)

    def test_plain_vocabulary_check_never_runs_lean(self):
        from unittest.mock import patch
        with patch.object(fel_lean, "run", side_effect=AssertionError("vocabulary needs no Lean")):
            self.adopt([{"kind": "definition", "term": "unrelated", "text": "An unrelated is a kind of object."}])
            world, result, verdicts = fel_lean.verify(self.checker())
        self.assertFalse(world.names)
        self.assertEqual(verdicts, {})

    def test_mathlib_link(self):
        link = {"kind": "definition", "term": "root_of", "text": "The square root of a ratio X is a ratio.",
                "slots": [{"name": "X", "type": "ratio"}], "lean": "Real.sqrt"}
        self.adopt([link])  # a math word fel.py computes itself needs no Lean
        if not LEAN_READY:
            # Without Lean the gate cannot check that any other link names a real constant, so it refuses it.
            _, problems = self.gate.add([{**link, "term": "arctangent_of", "text": "The arctangent of a ratio X is a ratio.",
                                          "lean": "Real.arctan"}])
            self.assertTrue(problems and "Lean is off" in problems[0], problems)
        self.assertRegex(self.world().source, r"@\[fel_def\] abbrev root_of_\w+ : ℝ → ℝ := Real.sqrt")

    def test_lean_link_must_be_a_name(self):
        _, problems = self.gate.add([{"kind": "definition", "term": "bad", "text": "The bad of a ratio X is a ratio.",
                                      "slots": [{"name": "X", "type": "ratio"}], "lean": "fun x => (sorry : ℝ)"}])
        self.assertTrue(any("lean must name one Lean constant" in p for p in problems), problems)

    def test_proof_scripts_cannot_switch_off_the_kernel(self):
        for script in ("sorry", "set_option debug.skipKernelTC true in\nexact h", "native_decide", "admit"):
            with self.subTest(script):
                self.assertIsNotNone(fel_lean.proof_problem(script))
        self.assertIsNone(fel_lean.proof_problem("fel_auto"))

    def test_command_line_goal(self):
        checker = self.checker()
        obs = self.find(checker, kind="observation", form="fel")
        self.adopt([{"kind": "hypothesis", "text": "battery_1 is safe.", "from": [obs]}])
        claim = self.find(self.checker(), kind="hypothesis")
        import contextlib, io
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            self.assertEqual(main(["lean", str(self.folder), "--goal", claim]), 0)
        self.assertIn("theorem proof_", out.getvalue())


class GateTests(Folder):
    def test_adopts_and_records_agreement(self):
        self.adopt(BATTERY)
        report = self.checker().report()
        self.assertEqual(report["proposed_definitions"], 0)
        self.assertEqual(report["definitions"], 6)

    def test_rejects_undefined_words_without_writing(self):
        before = (self.folder / "definitions").iterdir()
        _, problems = self.gate.add([{"kind": "definition", "term": "battery", "text": "A battery is a kind of object."},
                                     {"kind": "observation", "text": "The voltage of battery_9 is 3 V."}])
        self.assertTrue(problems and "FEL_UNDEFINED" in problems[0], problems)
        self.assertEqual(self.checker().report()["definitions"], 0)
        self.assertEqual(list(before), [])

    def test_batch_may_cite_itself_in_any_order(self):
        records = self.adopt([
            {"kind": "hypothesis", "text": "battery_1 is safe.", "from": ["#2"]},
            {"kind": "definition", "term": "safe", "text": "A battery B is safe means the voltage of B is at most 16.8 V.",
             "slots": [{"name": "B", "type": "battery"}]},
            {"kind": "observation", "text": "The voltage of battery_1 is 16 V."},
            {"kind": "definition", "term": "voltage_of", "text": "The voltage of a battery B is a voltage.",
             "slots": [{"name": "B", "type": "battery"}]},
            {"kind": "definition", "term": "battery_1", "text": "A battery named battery_1."},
            {"kind": "definition", "term": "battery", "text": "A battery is a kind of object."},
        ])
        self.assertEqual(records[0]["from"], [records[2]["id"]])
        self.assertIn(records[1]["id"], records[0]["uses"])

    def test_whole_batch_or_nothing(self):
        _, problems = self.gate.add([{"kind": "definition", "term": "battery", "text": "A battery is a kind of object."},
                                     {"kind": "definition", "term": "named", "text": "A battery named it."}])
        self.assertTrue(problems)
        self.assertEqual(self.checker().report()["definitions"], 0)

    def test_examples_rank_references_and_do_not_write(self):
        self.adopt(BATTERY)
        before = {p.relative_to(self.folder): p.read_bytes() for p in self.folder.rglob("*") if p.is_file()}
        references = self.gate.examples(self.checker(), "voltage", limit=1)
        self.assertIn("voltage", references)
        self.assertIn("sha256:", references)
        self.assertIn("not suggested facts", references)
        self.assertEqual(before, {p.relative_to(self.folder): p.read_bytes() for p in self.folder.rglob("*") if p.is_file()})

    def test_propose_retries_with_the_checker_errors(self):
        replies = [
            {"records": [{"kind": "definition", "term": "cell", "subkind": "word", "slots": [], "from": [], "proof": "",
                          "text": "A cell is a kind of thing."}]},
            {"records": [{"kind": "definition", "term": "cell", "subkind": "word", "slots": [], "from": [], "proof": "",
                          "text": "A cell is a kind of object."}]},
        ]
        client = FakeClient(replies)
        records, problems = self.gate.propose("A cell is a thing.", client=client, log=lambda *_: None)
        self.assertEqual(problems, [])
        self.assertEqual(records[0]["text"], "A cell is a kind of object.")
        retry = client.calls[1]["messages"][-1]["content"]
        self.assertIn("rejected", retry)
        self.assertIn("thing", retry)
        self.assertIn("Reference statements only", retry)
        self.assertIn("Standalone syntax example", retry)
        self.assertIn("Reference statements only", client.calls[0]["messages"][0]["content"])
        self.assertEqual(client.calls[0]["model"], "claude-opus-5-5")


class FakeClient:
    """Stands in for anthropic.Anthropic(): returns the given structured replies in order."""

    def __init__(self, replies):
        self.replies, self.calls = list(replies), []
        self.beta = self
        self.messages = self

    def create(self, **request):
        self.calls.append({**request, "messages": list(request["messages"])})
        text = json.dumps(self.replies.pop(0))
        block = type("Block", (), {"type": "text", "text": text})()
        return type("Response", (), {"stop_reason": "end_turn", "content": [block], "stop_details": None})()


@unittest.skipUnless(LEAN_READY, "needs the Lean project with Mathlib built")
class WithLean(Folder):
    def test_mathlib_links_are_checked(self):
        _, problems = self.gate.add([{"kind": "definition", "term": "bad_root", "text": "The bad root of a ratio X is a ratio.",
                                      "slots": [{"name": "X", "type": "ratio"}], "lean": "Real.notAFunction"}])
        self.assertTrue(problems and "Unknown" in problems[0], problems)
        self.adopt([{"kind": "definition", "term": "exp_of", "text": "The exponential of a ratio X is a ratio.",
                     "slots": [{"name": "X", "type": "ratio"}], "lean": "Real.exp"},
                    {"kind": "hypothesis", "text": "The exponential of 0 is 1.", "proof": "simp [fel_def]"}])

    def setUp(self):
        super().setUp()
        self.adopt(BATTERY)
        checker = self.checker()
        self.obs = self.find(checker, kind="observation", form="fel")
        self.safe = self.find(checker, term="safe")
        self.frame = self.find(checker, term="low_frame")

    def test_lean_checks_a_claim_and_reports_what_it_rests_on(self):
        self.adopt([{"kind": "hypothesis", "text": "battery_1 is safe.", "from": [self.obs, self.safe, self.frame],
                     "proof": "fel_auto"}])
        checker = self.checker()
        claim = self.find(checker, kind="hypothesis")
        self.assertIn(self.obs, checker.fel_cited[claim])
        conclusion = checker.assumptions()["conclusions"][claim]
        self.assertTrue(conclusion["valid_given_assumptions"])

    def test_a_wrong_claim_is_rejected(self):
        _, problems = self.gate.add([{"kind": "hypothesis", "text": "The voltage of battery_1 is at most 16 V.",
                                      "from": [self.obs], "proof": "fel_auto"}])
        self.assertTrue(problems and "FEL_LEAN" in problems[0], problems)

    def test_premises_left_out_of_from_cannot_be_used(self):
        _, problems = self.gate.add([{"kind": "hypothesis", "text": "battery_1 is safe.", "from": [self.safe],
                                      "proof": "fel_auto"}])
        self.assertTrue(problems, "the reading was not listed, so the claim must not check")

    def test_conflict_is_proved_in_lean(self):
        import contextlib, io
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            code = main(["lean", str(self.folder), "--json"])
        summary = json.loads(out.getvalue())
        self.assertEqual(code, 0, summary)
        self.assertEqual(summary["conflicts_proved"], [[self.frame, self.obs]])

    def test_contradictory_axioms_are_refused(self):
        self.adopt([{"kind": "definition", "term": "high", "subkind": "axiom", "text": "The voltage of battery_1 is at least 20 V."}])
        _, problems = self.gate.add([{"kind": "definition", "term": "low", "subkind": "axiom",
                                      "text": "The voltage of battery_1 is at most 10 V."}])
        self.assertTrue(any("proves False" in p for p in problems), problems)

    def test_axioms_not_in_from_are_refused(self):
        self.adopt([{"kind": "definition", "term": "cap", "subkind": "axiom", "text": "The voltage of battery_1 is at most 16 V."}])
        cap = self.find(self.checker(), term="cap")
        script = f"have h := cap_{cap[7:15]}\nfel_auto"
        _, problems = self.gate.add([{"kind": "hypothesis", "text": "battery_1 is safe.", "from": [self.safe], "proof": script}])
        self.assertTrue(any("axioms not in from" in p for p in problems), problems)
        self.adopt([{"kind": "hypothesis", "text": "battery_1 is safe.", "from": [self.safe, cap], "proof": "fel_auto"}])

if __name__ == "__main__":
    unittest.main()
