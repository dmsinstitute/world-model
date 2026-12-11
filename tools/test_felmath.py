"""Exact math in the FEL checker (written by Claude)."""
import testcache  # noqa: F401  (keeps the checker's cache out of ~/.cache)
import unittest

import fel
from gate import Gate
from test_fel_lean import Folder

LINKS = [("square_root_of", "The square root of a ratio X is a ratio.", "Real.sqrt"),
         ("exponential_of", "The exponential of a ratio X is a ratio.", "Real.exp"),
         ("logarithm_of", "The natural logarithm of a ratio X is a ratio.", "Real.log"),
         ("sine_of", "The sine of a ratio X is a ratio.", "Real.sin"),
         ("cosine_of", "The cosine of a ratio X is a ratio.", "Real.cos"),
         ("absolute_value_of", "The absolute value of a ratio X is a ratio.", "abs")]
DEFINITIONS = [{"id": f"sha256:{n:064x}", "kind": "definition", "subkind": "word", "term": term, "text": text, "lean": link,
                "slots": [{"name": "X", "type": "ratio"}]} for n, (term, text, link) in enumerate(LINKS, 1)]
DEFINITIONS.append({"id": f"sha256:{99:064x}", "kind": "definition", "subkind": "word", "term": "pi",
                    "text": "The number pi is a ratio.", "lean": "Real.pi", "slots": []})


class Bounds(unittest.TestCase):
    def setUp(self):
        self.env = fel.Environment(DEFINITIONS)

    def holds(self, text):
        return fel.holds(self.env.parse(text).ast, fel.collect_facts([], fel.math_links(self.env)))

    def test_exact_values(self):
        for text in ("The square root of 9 is 3.", "The square root of 0.25 is 0.5.", "The exponential of 0 is 1.",
                     "The natural logarithm of 1 is 0.", "The sine of 0 is 0.", "The cosine of 0 is 1.",
                     "The absolute value of -3 is 3."):
            with self.subTest(text):
                self.assertTrue(self.holds(text))

    def test_irrational_values_are_never_equal_to_a_decimal(self):
        for text in ("The square root of 2 is 1.4142135623730951.", "The exponential of 1 is 2.718281828459045.",
                     "The number pi is 3.141592653589793."):
            with self.subTest(text):
                self.assertFalse(self.holds(text))

    def test_bounds_separate_true_from_false(self):
        pairs = [("The square root of 2 is at most 1.41422.", "The square root of 2 is at most 1.41421."),
                 ("The exponential of 1 is at least 2.71828.", "The exponential of 1 is at least 2.71829."),
                 ("The natural logarithm of 10 is at most 2.302586.", "The natural logarithm of 10 is at most 2.302585."),
                 ("The sine of 3 is at least 0.14112.", "The sine of 3 is at least 0.14113."),
                 ("The cosine of 2 is at most -0.41614.", "The cosine of 2 is at most -0.41615."),
                 ("The number pi is between 3.14159 and 3.1416.", "The number pi is between 3.1416 and 3.1417."),
                 ("The exponential of -1 is at most 0.36788.", "The exponential of -1 is at most 0.36787.")]
        for true, false in pairs:
            with self.subTest(true):
                self.assertTrue(self.holds(true))
                self.assertFalse(self.holds(false))

    def test_undefined_values_are_not_bounded(self):
        self.assertFalse(self.holds("The square root of -1 is at least 0."))
        self.assertFalse(self.holds("The natural logarithm of 0 is at most 0."))


class Proofs(Folder):
    def setUp(self):
        super().setUp()
        self.adopt([{"kind": "definition", "term": term, "text": text, "lean": link, "slots": [{"name": "X", "type": "ratio"}]}
                    for term, text, link in LINKS])

    def claim(self, text):
        return {"kind": "hypothesis", "text": text, "from": [],
                "proof": {"steps": [{"rule": "compute", "statement": text, "from": []}]}}

    def test_compute_proves_math_claims_without_lean(self):
        records = self.adopt([self.claim("The square root of 2 is between 1.414 and 1.415.")])
        self.assertEqual(records[0]["checked"]["verifier"], fel.VERIFIER)

    def test_compute_refuses_a_wrong_claim(self):
        _, problems = self.gate.add([self.claim("The square root of 2 is at least 1.415.")])
        self.assertTrue(problems and "do not establish" in problems[0], problems)


if __name__ == "__main__":
    unittest.main()
