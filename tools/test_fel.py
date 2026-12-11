import testcache  # noqa: F401  (keeps the checker's cache out of ~/.cache)
import contextlib
import hashlib
import io
import json
import unittest

from fel import Environment, FLError, check_proof
from test_wmfs import Base as FolderBase
from wmfs import Checker, main, record_id

T1, T2 = "2026-01-02T00:00:00Z", "2026-01-03T00:00:00Z"


def word(term, text, slots=(), subkind="word", at=T1, supersedes=None, uses=None):
    record = {"kind": "definition", "owner": "a", "author": "a", "at": at, "form": "fel", "text": text, "term": term,
              "subkind": subkind, "slots": [{"name": n, "type": t} for n, t in slots], "supersedes": supersedes}
    if uses is not None:
        record["uses"] = uses
    record["id"] = record_id(record)
    return record


TYPES = [word(t, f"{'An' if t == 'actuator' or t == 'ESC' else 'A'} {t} is a kind of {p}.") for t, p in (
    ("actuator", "object"), ("motor", "actuator"), ("propeller", "object"), ("battery", "object"),
    ("ESC", "object"), ("quadcopter", "object"))]
NAMES = [word(n, f"{'An' if t == 'ESC' else 'A'} {t} named {n}.") for n, t in (
    ("motor_1", "motor"), ("motor_2", "motor"), ("motor_3", "motor"), ("prop_1", "propeller"), ("prop_2", "propeller"),
    ("prop_3", "propeller"), ("battery_1", "battery"), ("battery_2", "battery"), ("esc_1", "ESC"), ("quad_1", "quadcopter"))]
PATTERNS = [
    word("drives", "A motor M drives a propeller P.", [("M", "motor"), ("P", "propeller")]),
    word("powers", "A battery B powers an ESC E.", [("B", "battery"), ("E", "ESC")]),
    word("commands", "An ESC E commands a motor M.", [("E", "ESC"), ("M", "motor")]),
    word("voltage_of", "The voltage of a battery B is a voltage.", [("B", "battery")]),
    word("max_voltage_of", "The maximum voltage of an ESC E is a voltage.", [("E", "ESC")]),
    word("current_of", "The current of an ESC E is a current.", [("E", "ESC")]),
    word("thrust_of", "The thrust of a motor M is a force.", [("M", "motor")]),
    word("hover_current", "The hover current of a quadcopter Q at a payload of a mass W is a current.",
         [("Q", "quadcopter"), ("W", "mass")]),
]
FAILURES = [word("acme_failure", "A motor M has a failure.", [("M", "motor")]),
            word("shared_failure", "A motor M has a failure.", [("M", "motor")])]
VOCABULARY = TYPES + NAMES + PATTERNS + FAILURES

RULE = "If a battery B powers an ESC E, then the voltage of B is at most the maximum voltage of E."


class Base(unittest.TestCase):
    def setUp(self):
        self.env = Environment(VOCABULARY)
        self.assertEqual(self.env.errors, {})

    def code(self, text):
        with self.assertRaises(FLError) as caught:
            self.env.parse(text)
        return caught.exception.code

    def proof_code(self, proof, goal, premises=None, definitions=()):
        with self.assertRaises(FLError) as caught:
            check_proof(self.env, proof, self.env.parse(goal).ast, premises or {}, set(definitions))
        return caught.exception.code


class Accepted(Base):
    def test_statements(self):
        for text in (
            "motor_1 drives prop_1.",
            "battery_1 powers esc_1.",
            "The voltage of battery_1 is at most 16.8 V.",
            "The voltage of battery_1 is between 14 V and 16.8 V.",
            RULE,
            "Every motor M, the thrust of M is at least 0 N.",
            "(motor_1 drives prop_1 and esc_1 commands motor_1) or motor_2 drives prop_1.",
            "The hover current of quad_1 at a payload of 100 g is between 18 A and 24 A.",
            "The current of esc_1 is at least 1200 mA.",
        ):
            with self.subTest(text):
                self.env.parse(text)

    def test_unit_conversion_is_exact(self):
        self.assertEqual(self.env.parse("The current of esc_1 is at least 1200 mA.").ast,
                         self.env.parse("The current of esc_1 is at least 1.2 A.").ast)

    def test_tolerance_expands_to_range(self):
        self.assertEqual(self.env.parse("The voltage of battery_1 is 12 V plus or minus 5 percent.").ast,
                         self.env.parse("The voltage of battery_1 is between 11.4 V and 12.6 V.").ast)

    def test_word_order_is_meaning(self):
        follows = word("follows", "A motor M follows a motor N.", [("M", "motor"), ("N", "motor")])
        env = Environment(VOCABULARY + [follows])
        self.assertNotEqual(env.parse("motor_1 follows motor_2.").ast, env.parse("motor_2 follows motor_1.").ast)

    def test_named_sense_resolves_ambiguity(self):
        self.assertEqual(self.env.parse("motor_1 has a acme_failure.").uses,
                         {FAILURES[0]["id"], NAMES[0]["id"]})

    def test_uses_lists_each_word(self):
        uses = self.env.parse("motor_1 drives prop_1.").uses
        self.assertEqual(uses, {PATTERNS[0]["id"], NAMES[0]["id"], NAMES[3]["id"]})

    def test_rule_proof_by_instantiation(self):
        rule = "premise-rule"
        fact = "premise-fact"
        goal = "The voltage of battery_1 is at most the maximum voltage of esc_1."
        premises = {rule: self.env.parse(RULE).ast, fact: self.env.parse("battery_1 powers esc_1.").ast}
        proof = {"steps": [
            {"rule": "premise", "record": rule, "statement": RULE},
            {"rule": "premise", "record": fact, "statement": "battery_1 powers esc_1."},
            {"rule": "instantiate", "from": [1], "statement": "Every ESC E, if battery_1 powers E, then the voltage of battery_1 is at most the maximum voltage of E."},
            {"rule": "instantiate", "from": [3], "statement": "If battery_1 powers esc_1, then " + goal[0].lower() + goal[1:]},
            {"rule": "modus_ponens", "from": [4, 2], "statement": goal},
        ]}
        check_proof(self.env, proof, self.env.parse(goal).ast, premises, set())

    def test_compute_literals(self):
        goal = "14.8 V is at most 16.8 V."
        check_proof(self.env, {"steps": [{"rule": "compute", "statement": goal}]}, self.env.parse(goal).ast, {}, set())

    def test_compute_with_arithmetic(self):
        goal = "The sum of 1.5 V and 2 V is at most 3.5 V."
        check_proof(self.env, {"steps": [{"rule": "compute", "statement": goal}]}, self.env.parse(goal).ast, {}, set())

    def test_assume_and_discharge(self):
        goal = "If motor_1 drives prop_1, then motor_1 drives prop_1."
        proof = {"steps": [
            {"rule": "assume", "statement": "motor_1 drives prop_1."},
            {"rule": "discharge", "assumption": 1, "from": [1], "statement": goal},
        ]}
        check_proof(self.env, proof, self.env.parse(goal).ast, {}, set())

    def test_unfold(self):
        means = word("spins", "A motor M spins a propeller P means M drives P.", [("M", "motor"), ("P", "propeller")])
        env = Environment(VOCABULARY + [means])
        self.assertEqual(env.errors, {})
        start, goal = "motor_1 spins prop_1.", "motor_1 drives prop_1."
        proof = {"steps": [
            {"rule": "premise", "record": "p", "statement": start},
            {"rule": "unfold", "definition": means["id"], "from": [1], "statement": goal},
        ]}
        check_proof(env, proof, env.parse(goal).ast, {"p": env.parse(start).ast}, {means["id"]})


class Rejected(Base):
    def test_statements(self):
        for text, code in (
            ("prop_1 drives motor_1.", "FEL_SLOT_TYPE"),
            ("battery_1 drives prop_1.", "FEL_SLOT_TYPE"),
            ("motor_1 drives.", "FEL_SLOT_MISSING"),
            ("It drives prop_1.", "FEL_PRONOUN"),
            ("The rated torque of motor_1 is at least 1 N m.", "FEL_UNDEFINED"),
            ("The voltage of battery_1 is at most 5 A.", "FEL_DIMENSION"),
            ("motor_1 drives prop_1 and motor_2 drives prop_2 or motor_3 drives prop_3.", "FEL_MIXED_LOGIC"),
            ("motor_1 has a failure.", "FEL_AMBIGUOUS"),
            ("If a battery B powers an ESC E, then the voltage of X is at most 5 V.", "FEL_SCOPE"),
            ("drives motor_1 prop_1.", "FEL_NO_PARSE"),
        ):
            with self.subTest(text):
                self.assertEqual(self.code(text), code)

    def test_wiring_fault(self):
        goal = "The voltage of battery_2 is at most the maximum voltage of esc_1."
        facts = ["The voltage of battery_2 is 25.2 V.", "The maximum voltage of esc_1 is 16.8 V."]
        premises = {f"p{i}": self.env.parse(t).ast for i, t in enumerate(facts)}
        proof = {"steps": [
            {"rule": "premise", "record": "p0", "statement": facts[0]},
            {"rule": "premise", "record": "p1", "statement": facts[1]},
            {"rule": "compute", "from": [1, 2], "statement": goal},
        ]}
        self.assertEqual(self.proof_code(proof, goal, premises), "FEL_PROOF_STEP")

    def test_proof_goal(self):
        proof = {"steps": [{"rule": "compute", "statement": "14.8 V is at most 16.8 V."}]}
        self.assertEqual(self.proof_code(proof, "1 V is at most 2 V."), "FEL_PROOF_GOAL")

    def test_proof_premise(self):
        proof = {"steps": [{"rule": "premise", "record": "absent", "statement": "motor_1 drives prop_1."}]}
        self.assertEqual(self.proof_code(proof, "motor_1 drives prop_1."), "FEL_PROOF_PREMISE")

    def test_open_assumption(self):
        proof = {"steps": [{"rule": "assume", "statement": "motor_1 drives prop_1."}]}
        self.assertEqual(self.proof_code(proof, "motor_1 drives prop_1."), "FEL_PROOF_STEP")

    def test_no_sorry(self):
        proof = {"steps": [{"rule": "sorry", "statement": "motor_1 drives prop_1."}]}
        self.assertEqual(self.proof_code(proof, "motor_1 drives prop_1."), "FEL_PROOF_STEP")

    def test_compute_needs_both_bounds(self):
        goal = "The voltage of battery_1 is at most 16.8 V."
        self.assertEqual(self.proof_code({"steps": [{"rule": "compute", "statement": goal}]}, goal), "FEL_PROOF_STEP")

    def test_definition_slot_mismatch(self):
        bad = word("bad", "A motor M drives.", [("M", "motor"), ("P", "propeller")])
        self.assertEqual(Environment(VOCABULARY + [bad]).errors[bad["id"]].code, "FEL_DEFINITION")

    def test_definition_cycle(self):
        one = word("one", "A motor M ones means M twos.", [("M", "motor")])
        two = word("two", "A motor M twos means M ones.", [("M", "motor")])
        errors = Environment(VOCABULARY + [one, two]).errors
        self.assertEqual({errors[one["id"]].code, errors[two["id"]].code}, {"FEL_DEFINITION"})

    def test_undefined_word_offers_senses(self):
        rated = word("rated_continuous", "The rated_continuous torque of a motor M is a torque.", [("M", "motor")])
        env = Environment(VOCABULARY + [rated])
        with self.assertRaises(FLError) as caught:
            env.parse("The rated torque of motor_1 is at least 1 N m.")
        self.assertEqual(caught.exception.candidates, ["rated_continuous"])


class Soundness(Base):
    """Proofs of statements that do not follow must be refused."""

    def setUp(self):
        super().setUp()
        self.linked = word("linked", "A motor M is linked to a motor N.", [("M", "motor"), ("N", "motor")])
        self.env = Environment(VOCABULARY + [self.linked])

    def test_instantiate_cannot_capture(self):
        start = "Every motor X, every motor Y, X is linked to Y."
        goal = "Every motor Y, Y is linked to Y."
        steps = [{"rule": "premise", "record": "p", "statement": start},
                 {"rule": "instantiate", "from": [1], "vars": {"Y": "motor"}, "statement": goal}]
        code = self.proof_code({"steps": steps}, goal, {"p": self.env.parse(start).ast})
        self.assertEqual(code, "FEL_PROOF_STEP")

    def test_instantiate_checks_type(self):
        noted = word("noted", "An object X is noted.", [("X", "object")])
        self.env = Environment(VOCABULARY + [noted])
        start, goal = "Every motor M, M is noted.", "prop_1 is noted."
        steps = [{"rule": "premise", "record": "p", "statement": start},
                 {"rule": "instantiate", "from": [1], "statement": goal}]
        self.assertEqual(self.proof_code({"steps": steps}, goal, {"p": self.env.parse(start).ast}), "FEL_PROOF_STEP")

    def test_generalize_needs_arbitrary_variable(self):
        goal = "If motor_1 drives prop_1, then every motor X, X drives prop_1."
        steps = [{"rule": "assume", "vars": {"X": "motor"}, "statement": "X drives prop_1."},
                 {"rule": "generalize", "from": [1], "statement": "Every motor X, X drives prop_1."}]
        self.assertEqual(self.proof_code({"steps": steps}, goal), "FEL_PROOF_STEP")

    def test_modus_ponens_needs_the_antecedent(self):
        rule = "If motor_1 drives prop_1, then motor_2 drives prop_2."
        other = "motor_3 drives prop_3."
        goal = "motor_2 drives prop_2."
        premises = {"r": self.env.parse(rule).ast, "o": self.env.parse(other).ast}
        steps = [{"rule": "premise", "record": "r", "statement": rule},
                 {"rule": "premise", "record": "o", "statement": other},
                 {"rule": "modus_ponens", "from": [1, 2], "statement": goal}]
        self.assertEqual(self.proof_code({"steps": steps}, goal, premises), "FEL_PROOF_STEP")

    def test_compute_is_not_rounded(self):
        goal = "16.80001 V is at most 16.8 V."
        self.assertEqual(self.proof_code({"steps": [{"rule": "compute", "statement": goal}]}, goal), "FEL_PROOF_STEP")

    def test_range_must_fit_entirely(self):
        fact = "The voltage of battery_1 is between 14 V and 17 V."
        goal = "The voltage of battery_1 is at most 16.8 V."
        steps = [{"rule": "premise", "record": "p", "statement": fact},
                 {"rule": "compute", "from": [1], "statement": goal}]
        self.assertEqual(self.proof_code({"steps": steps}, goal, {"p": self.env.parse(fact).ast}), "FEL_PROOF_STEP")

    def test_cannot_cite_a_later_step(self):
        goal = "motor_1 drives prop_1."
        steps = [{"rule": "and_elim", "from": [2], "statement": goal},
                 {"rule": "assume", "statement": "motor_1 drives prop_1 and motor_2 drives prop_2."}]
        self.assertEqual(self.proof_code({"steps": steps}, goal), "FEL_PROOF_STEP")

    def test_assumption_survives_unrelated_discharge(self):
        goal = "If motor_2 drives prop_2, then motor_1 drives prop_1."
        steps = [{"rule": "assume", "statement": "motor_1 drives prop_1."},
                 {"rule": "assume", "statement": "motor_2 drives prop_2."},
                 {"rule": "discharge", "assumption": 2, "from": [1], "statement": goal}]
        self.assertEqual(self.proof_code({"steps": steps}, goal), "FEL_PROOF_STEP")


def statement(text, env, at=T1, premises=(), checked=None, uses=None):
    record = {"kind": "hypothesis", "owner": "a", "author": "a", "at": at, "form": "fel", "text": text,
              "from": list(premises), "checked": checked, "prediction": None, "evidence": None,
              "uses": sorted(env.parse(text).uses) if uses is None else uses}
    record["id"] = record_id(record)
    return record


class Folder(FolderBase):
    def setUp(self):
        super().setUp()
        self.env = Environment(VOCABULARY)
        self.vocabulary = self.relink(VOCABULARY)
        self.env = Environment(self.vocabulary)

    @staticmethod
    def relink(records):
        """Recompute ids and uses in dependency order, since uses is hashed."""
        done, renamed, remaining = [], {}, list(records)
        while remaining:
            env = Environment(records)
            progress = False
            for record in list(remaining):
                needed = env.uses[record["id"]]
                if needed <= set(renamed):
                    slots = [(s["name"], s["type"]) for s in record["slots"]]
                    new = word(record["term"], record["text"], slots, record["subkind"], record["at"], record["supersedes"],
                               sorted(renamed[item] for item in needed))
                    renamed[record["id"]] = new["id"]
                    done.append(new)
                    remaining.remove(record)
                    progress = True
            assert progress
        return done

    def errors(self, folder):
        checker = Checker(folder)
        report = checker.run()
        return checker, report

    def test_accepts_fl_records(self):
        record = statement("motor_1 drives prop_1.", self.env)
        checker, report = self.errors(self.build(definitions=self.vocabulary, hypotheses=[record]))
        self.assertEqual(checker.errors, [])
        self.assertEqual(report["informal_statements"], 0)

    def test_rejects_bad_statement_with_detail(self):
        good = statement("motor_1 drives prop_1.", self.env)
        bad = {**good, "text": "prop_1 drives motor_1."}
        bad["id"] = record_id(bad)
        checker, _ = self.errors(self.build(definitions=self.vocabulary, hypotheses=[bad]))
        self.assertEqual(checker.errors[0]["code"], "E_FEL")
        self.assertEqual(checker.errors[0]["fel"]["code"], "FEL_SLOT_TYPE")

    def test_uses_must_match(self):
        record = statement("motor_1 drives prop_1.", self.env, uses=[])
        checker, _ = self.errors(self.build(definitions=self.vocabulary, hypotheses=[record]))
        self.assertEqual(checker.errors[0]["fel"]["code"], "FEL_USES")

    def superseded(self):
        old = next(r for r in self.vocabulary if r["term"] == "drives")
        new = word("drives", "A motor M drives a propeller P.", [("M", "motor"), ("P", "propeller")], at=T2,
                   supersedes=old["id"], uses=old["uses"])
        return old, new

    def test_old_statement_keeps_its_pinned_meaning(self):
        _, new = self.superseded()
        record = statement("motor_1 drives prop_1.", self.env, at=T1)
        checker, report = self.errors(self.build(definitions=self.vocabulary + [new], hypotheses=[record]))
        self.assertEqual(checker.errors, [])
        self.assertEqual(report["records_on_superseded_definitions"], 1)

    def test_new_statement_cannot_pin_a_superseded_version(self):
        _, new = self.superseded()
        record = statement("motor_1 drives prop_1.", self.env, at=T2)
        checker, _ = self.errors(self.build(definitions=self.vocabulary + [new], hypotheses=[record]))
        self.assertEqual(checker.errors[0]["fel"]["code"], "FEL_USES")

    def proved(self, proof, tamper=False):
        content = json.dumps(proof).encode()
        digest = hashlib.sha256(content).hexdigest()
        return digest, content + (b" " if tamper else b"")

    def run_with_proof(self, goal, premises, proof, tamper=False):
        digest, content = self.proved(proof, tamper)
        checked = {"verifier": "fel-0.1", "ref": f"proofs/{digest}.json"}
        record = statement(goal, self.env, at=T2, premises=[p["id"] for p in premises], checked=checked)
        folder = self.build(definitions=self.vocabulary, hypotheses=list(premises) + [record])
        (folder / "proofs").mkdir()
        (folder / "proofs" / f"{digest}.json").write_bytes(content)
        return self.errors(folder)[0]

    def test_valid_proof_is_accepted(self):
        fact = statement("motor_1 drives prop_1.", self.env)
        proof = {"steps": [{"rule": "premise", "record": fact["id"], "statement": fact["text"]}]}
        self.assertEqual(self.run_with_proof(fact["text"], [fact], proof).errors, [])

    def test_invalid_proof_is_rejected(self):
        fact = statement("motor_1 drives prop_1.", self.env)
        proof = {"steps": [{"rule": "premise", "record": fact["id"], "statement": fact["text"]}]}
        checker = self.run_with_proof("motor_2 drives prop_2.", [fact], proof)
        self.assertEqual(checker.errors[0]["fel"]["code"], "FEL_PROOF_GOAL")

    def test_tampered_proof_is_rejected(self):
        fact = statement("motor_1 drives prop_1.", self.env)
        proof = {"steps": [{"rule": "premise", "record": fact["id"], "statement": fact["text"]}]}
        checker = self.run_with_proof(fact["text"], [fact], proof, tamper=True)
        self.assertIn("hash", checker.errors[0]["message"])

    def test_informal_records_are_unaffected(self):
        checker, report = self.errors(self.build(definitions=self.vocabulary))
        self.assertEqual(checker.errors, [])
        self.assertEqual(report["records_on_superseded_definitions"], 0)


class Assumptions(Folder):
    """Tracking what a conclusion rests on, and checking assumptions against the WM."""

    def frame(self, term, text):
        return word(term, text, subkind="assumption", uses=sorted(self.env.parse(text).uses))

    def observed(self, text):
        record = {"kind": "observation", "owner": "a", "author": "a", "at": T1, "form": "fel", "text": text,
                  "link": None, "link_sha256": None, "measured": None, "agreement": None,
                  "uses": sorted(self.env.parse(text).uses)}
        record["id"] = record_id(record)
        return record

    def setUp(self):
        super().setUp()
        self.low = self.frame("battery_rating", "The voltage of battery_1 is at most 16.8 V.")
        self.high = self.frame("battery_charged", "The voltage of battery_1 is at least 20 V.")
        self.proofs = {}

    def verified(self, goal, premises, cites):
        """A hypothesis whose proof cites only cites, though from lists all of premises."""
        steps = [{"rule": "premise", "record": c["id"], "statement": c["text"]} for c in cites]
        steps.append({"rule": "compute", "statement": goal, "from": list(range(1, len(cites) + 1))})
        digest, content = self.proved({"steps": steps})
        self.proofs[digest] = content
        checked = {"verifier": "fel-0.1", "ref": f"proofs/{digest}.json"}
        return statement(goal, self.env, at=T2, premises=[p["id"] for p in premises], checked=checked)

    def track(self, definitions=(), hypotheses=(), observations=()):
        folder = self.build(definitions=self.vocabulary + list(definitions), hypotheses=hypotheses, observations=observations)
        (folder / "proofs").mkdir()
        for digest, content in self.proofs.items():
            (folder / "proofs" / f"{digest}.json").write_bytes(content)
        checker, report = self.errors(folder)
        self.assertEqual(checker.errors, [])
        return checker.assumptions(), report

    def test_verified_conclusion_rests_on_its_assumption(self):
        safe = self.verified("The voltage of battery_1 is at most 25.2 V.", [self.low], [self.low])
        tracked, report = self.track([self.low], [safe])
        row = tracked["conclusions"][safe["id"]]
        self.assertEqual(row["rests_on"], [self.low["id"]])
        self.assertTrue(row["valid_given_assumptions"])
        self.assertEqual(report["conclusions_valid_given_assumptions"], 1)

    def test_assumptions_carry_through_chains(self):
        safe = self.verified("The voltage of battery_1 is at most 25.2 V.", [self.low], [self.low])
        later = statement("The voltage of battery_1 is at most 30 V.", self.env, at=T2, premises=[safe["id"]])
        row = self.track([self.low], [safe, later])[0]["conclusions"][later["id"]]
        self.assertEqual(row["rests_on"], [self.low["id"]])
        self.assertEqual(row["unverified_links"], [later["id"]])
        self.assertFalse(row["valid_given_assumptions"])

    def test_verified_step_on_an_unverified_one_is_not_valid(self):
        guess = statement("The voltage of battery_1 is at most 16.8 V.", self.env, premises=[self.low["id"]])
        top = self.verified("The voltage of battery_1 is at most 25.2 V.", [guess], [guess])
        row = self.track([self.low], [guess, top])[0]["conclusions"][top["id"]]
        self.assertEqual(row["unverified_links"], [guess["id"]])
        self.assertEqual(row["rests_on"], [self.low["id"]])

    def test_a_proof_rests_only_on_what_it_cites(self):
        safe = self.verified("The voltage of battery_1 is at most 25.2 V.", [self.low, self.high], [self.low])
        unproved = statement("The voltage of battery_1 is at most 25.2 V.", self.env, premises=[self.low["id"], self.high["id"]])
        tracked = self.track([self.low, self.high], [safe, unproved])[0]["conclusions"]
        self.assertEqual(tracked[safe["id"]]["rests_on"], [self.low["id"]])
        self.assertEqual(len(tracked[unproved["id"]]["rests_on"]), 2)

    def test_assumption_conflicting_with_a_measurement(self):
        measured = self.observed("The voltage of battery_1 is 25.2 V.")
        within = self.observed("The voltage of battery_1 is 15 V.")
        tracked, report = self.track([self.low], observations=[measured, within])
        frame = tracked["assumptions"][self.low["id"]]
        self.assertEqual(frame["conflicts_with_observations"], [measured["id"]])
        self.assertEqual(report["assumptions_conflicting_with_observations"], 1)

    def test_conflicts_with_negation_and_ranges(self):
        powered = self.frame("wired", "battery_1 powers esc_1.")
        for text in ("not battery_1 powers esc_1.", "The voltage of battery_1 is between 17 V and 18 V."):
            with self.subTest(text):
                target = powered if text.startswith("not") else self.low
                clash = self.observed(text)
                tracked, _ = self.track([powered, self.low], observations=[clash])
                self.assertEqual(tracked["assumptions"][target["id"]]["conflicts_with_observations"], [clash["id"]])

    def test_clashing_assumptions_are_flagged(self):
        both = statement("The voltage of battery_1 is at most 25.2 V.", self.env, premises=[self.low["id"], self.high["id"]])
        tracked, report = self.track([self.low, self.high], [both])
        self.assertEqual(tracked["assumptions"][self.low["id"]]["conflicts_with_assumptions"], [self.high["id"]])
        self.assertTrue(tracked["conclusions"][both["id"]]["assumptions_clash"])
        self.assertEqual(report["conclusions_on_clashing_assumptions"], 1)

    def test_contradicted_prediction_blames_its_assumptions(self):
        reading = self.observed("The voltage of battery_1 is 25.2 V.")
        forecast = {**statement("The voltage of battery_1 is at most 25.2 V.", self.env, premises=[self.low["id"]]),
                    "prediction": {"quantity": "v", "min": None, "max": "16.8", "unit": "V"}}
        forecast["id"] = record_id(forecast)
        verdict = {**statement("The voltage of battery_1 is 25.2 V.", self.env, premises=[reading["id"]]),
                   "evidence": {"observation": reading["id"], "hypothesis": forecast["id"],
                                "relation": "contradicts", "method": "judged"}}
        verdict["id"] = record_id(verdict)
        tracked, report = self.track([self.low], [forecast, verdict], [reading])
        self.assertEqual(tracked["assumptions"][self.low["id"]]["contradicted_predictions"], [forecast["id"]])
        self.assertEqual(report["assumptions_under_contradicted_predictions"], 1)

    def test_contradiction_rule_uses_the_wider_bounds(self):
        for frame, supposed in (
            ("The voltage of battery_1 is between 14 V and 16.8 V.", "The voltage of battery_1 is 25.2 V."),
            ("The voltage of battery_1 is 12 V.", "The voltage of battery_1 is 25.2 V."),
            ("The voltage of battery_1 is between 14 V and 16.8 V.", "The voltage of battery_1 is between 16.9 V and 18 V."),
            ("The voltage of battery_1 is at most 16.8 V.", "not the voltage of battery_1 is at most 30 V."),
        ):
            with self.subTest(frame=frame, supposed=supposed):
                conclusion = f"If {supposed[0].lower() + supposed[1:-1]}, then not battery_1 powers esc_1."
                proof = {"steps": [
                    {"rule": "assume", "statement": supposed},
                    {"rule": "premise", "record": "r", "statement": frame},
                    {"rule": "contradiction", "statement": "not battery_1 powers esc_1.", "from": [1, 2]},
                    {"rule": "discharge", "assumption": 1, "from": [3], "statement": conclusion}]}
                check_proof(self.env, proof, self.env.parse(conclusion).ast, {"r": self.env.parse(frame).ast}, set())

    def test_overlapping_bounds_do_not_contradict(self):
        proof = {"steps": [
            {"rule": "assume", "statement": "The voltage of battery_1 is 15 V."},
            {"rule": "premise", "record": "r", "statement": "The voltage of battery_1 is between 14 V and 16.8 V."},
            {"rule": "contradiction", "statement": "not battery_1 powers esc_1.", "from": [1, 2]}]}
        with self.assertRaises(FLError):
            check_proof(self.env, proof, self.env.parse("not battery_1 powers esc_1.").ast,
                        {"r": self.env.parse(proof["steps"][1]["statement"]).ast}, set())

class Changes(Assumptions):
    """The review view of a task: what it added, each claim's why, and what needs a person."""

    def define(self, term, text, slots, at=T1, supersedes=None):
        draft = word(term, text, slots, at=at, supersedes=supersedes)
        return word(term, text, slots, at=at, supersedes=supersedes,
                    uses=sorted(Environment(self.vocabulary + [draft]).uses[draft["id"]]))

    def setUp(self):
        super().setUp()
        self.safe = self.define("safe", "A battery B is safe means the voltage of B is at most 16.8 V.", [("B", "battery")])
        self.reading = self.observed("The voltage of battery_1 is 15 V.")

    def judged_safe(self, definition):
        bound = "The voltage of battery_1 is at most 16.8 V."
        steps = [{"rule": "premise", "record": self.reading["id"], "statement": self.reading["text"]},
                 {"rule": "compute", "statement": bound, "from": [1]},
                 {"rule": "fold", "statement": "battery_1 is safe.", "from": [2], "definition": definition["id"]}]
        digest, content = self.proved({"steps": steps})
        self.proofs[digest] = content
        checked = {"verifier": "fel-0.1", "ref": f"proofs/{digest}.json"}
        return statement("battery_1 is safe.", self.env_with(definition), at=T2,
                         premises=[self.reading["id"], definition["id"]], checked=checked)

    def env_with(self, *definitions):
        return Environment(self.vocabulary + list(definitions))

    def changes(self, before, definitions=(), hypotheses=(), observations=()):
        folder = self.build(definitions=self.vocabulary + list(definitions), hypotheses=hypotheses, observations=observations)
        (folder / "proofs").mkdir()
        for digest, content in self.proofs.items():
            (folder / "proofs" / f"{digest}.json").write_bytes(content)
        checker, _ = self.errors(folder)
        self.assertEqual(checker.errors, [])
        known = {r["id"] for r in self.vocabulary} | {r["id"] for r in before}
        return checker.changes(known), folder

    def test_a_claim_shows_its_why(self):
        claim = self.judged_safe(self.safe)
        changed, _ = self.changes([], [self.safe], [claim], [self.reading])
        self.assertEqual([m["term"] for m in changed["meanings"]], ["safe"])
        row = changed["claims"][0]
        self.assertEqual(row["because_of"], [self.safe["id"]])
        self.assertTrue(row["valid_given_assumptions"])
        self.assertEqual(changed["concerns"], [])

    def test_a_changed_value_flags_earlier_conclusions(self):
        claim = self.judged_safe(self.safe)
        stricter = self.define("safe", "A battery B is safe means the voltage of B is at most 12 V.", [("B", "battery")],
                               at="2026-01-04T00:00:00Z", supersedes=self.safe["id"])
        unrelated = statement("motor_1 drives prop_1.", self.env)
        changed, _ = self.changes([self.safe, claim, self.reading, unrelated], [self.safe, stricter],
                                  [claim, unrelated], [self.reading])
        meaning = changed["meanings"][0]
        self.assertEqual(meaning["replaces"], self.safe["text"])
        self.assertEqual(meaning["earlier_conclusions_affected"], 1)
        self.assertEqual([c["record"] for c in changed["concerns"]], [stricter["id"]])

    def test_a_new_claim_on_a_replaced_meaning_needs_review(self):
        claim = self.judged_safe(self.safe)
        stricter = self.define("safe", "A battery B is safe means the voltage of B is at most 12 V.", [("B", "battery")],
                               at="2026-01-04T00:00:00Z", supersedes=self.safe["id"])
        changed, _ = self.changes([self.reading], [self.safe, stricter], [claim], [self.reading])
        issues = {c["record"]: c["issue"] for c in changed["concerns"]}
        self.assertIn("since been replaced", issues[claim["id"]])

    def test_only_new_conflicts_need_review(self):
        clash = self.observed("The voltage of battery_1 is 25.2 V.")
        fresh, _ = self.changes([self.low], [self.low], observations=[clash])
        self.assertEqual([c["record"] for c in fresh["concerns"]], [self.low["id"]])
        old, _ = self.changes([self.low, clash], [self.low], observations=[clash])
        self.assertEqual(old["concerns"], [])

    def test_unverified_claims_need_review(self):
        guess = statement("battery_1 is safe.", self.env_with(self.safe), premises=[self.safe["id"]])
        changed, _ = self.changes([self.safe], [self.safe], [guess])
        self.assertEqual(changed["claims"][0]["because_of"], [self.safe["id"]])
        self.assertIn("unverified", changed["concerns"][0]["issue"])

    def test_command_line(self):
        claim = self.judged_safe(self.safe)
        _, folder = self.changes([], [self.safe], [claim], [self.reading])
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            self.assertEqual(main(["changes", str(folder), "--since", T2]), 0)
        self.assertIn("because A battery B is safe means", output.getvalue())
        self.assertIn("Changes: 0 meanings, 0 assumptions, 1 claims, 0 observations", output.getvalue())


if __name__ == "__main__":
    unittest.main()


class InputHelp(unittest.TestCase):
    def test_references_rank_and_exclude_superseded_definitions(self):
        from fel import input_examples
        old = word("motor", "A motor is a kind of object.")
        new = word("motor", "A motor is a kind of actuator.", at=T2, supersedes=old["id"])
        refs = input_examples([old, TYPES[0], new], "motor", limit=1)
        self.assertEqual(refs[0]["record"], new["id"])
        self.assertIn("not evidence", refs[0]["label"])

    def test_empty_vocabulary_has_standalone_example(self):
        from fel import input_examples
        self.assertEqual(input_examples([])[0]["label"], "standalone definition example")

    def test_cli_rejection_includes_examples(self):
        import tempfile
        from pathlib import Path
        from fel import main
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "definitions.jsonl"
            path.write_text("")
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                self.assertEqual(main(["check", str(path), "nonsense."]), 1)
            self.assertTrue(json.loads(out.getvalue())["examples"])
