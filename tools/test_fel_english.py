"""Plain-English forms added to FEL: kinds, subject quantifiers, unnamed noun phrases, "it", "is not"."""
import testcache  # noqa: F401  (keeps the checker's cache out of ~/.cache)
import unittest

from fel import Environment, FLError, check_proof
from test_fel import word

KINDS = [word(t, f"{'An' if t[0] in 'aeiou' else 'A'} {t} is a kind of {p}.") for t, p in (
    ("animal", "object"), ("canid", "animal"), ("dog", "canid"), ("cat", "animal"), ("person", "object"))]
WORDS = [
    word("chases", "An animal X chases an animal Y.", [("X", "animal"), ("Y", "animal")]),
    word("sleeps", "An animal X sleeps.", [("X", "animal")]),
    word("eats", "An animal X eats.", [("X", "animal")]),
    word("hungry", "An object X is hungry.", [("X", "object")]),
    word("feeds", "A person X feeds an animal Y.", [("X", "person"), ("Y", "animal")]),
    word("rex", "A dog named Rex."),
    word("tom", "A cat named Tom."),
]


class English(unittest.TestCase):
    def setUp(self):
        self.env = Environment(KINDS + WORDS)
        self.assertEqual(self.env.errors, {})

    def ast(self, text):
        return self.env.parse(text).ast

    def code(self, text):
        with self.assertRaises(FLError) as caught:
            self.env.parse(text)
        return caught.exception.code

    def test_kind_membership(self):
        self.assertEqual(self.ast("Rex is a dog."), ("isa", ("name", "Rex"), "dog"))
        self.assertEqual(self.ast("Rex is not a cat."), ("not", ("isa", ("name", "Rex"), "cat")))

    def test_subject_quantifiers(self):
        self.assertEqual(self.ast("Every dog is a canid."), ("every", "dog", "_0", ("isa", ("var", "_0"), "canid")))
        self.assertEqual(self.ast("No dog is a cat."), ("every", "dog", "_0", ("not", ("isa", ("var", "_0"), "cat"))))
        self.assertEqual(self.ast("Some dog is hungry.")[:3], ("some", "dog", "_0"))

    def test_same_meaning_as_named_form(self):
        from fel import same
        self.assertTrue(same(self.ast("Every dog is a canid."), self.ast("Every dog X, X is a canid.")))
        self.assertTrue(same(self.ast("Every dog chases a cat."), self.ast("Every dog X, X chases a cat C.")))

    def test_unnamed_noun_phrase_is_some_inside_every(self):
        ast = self.ast("Every dog chases a cat.")
        self.assertEqual(ast[0], "every")
        self.assertEqual(ast[3][0], "some")

    def test_if_then_with_or_without_comma(self):
        from fel import same
        self.assertTrue(same(self.ast("If Rex is hungry then Rex eats."), self.ast("If Rex is hungry, then Rex eats.")))

    def test_it_with_one_thing(self):
        from fel import same
        self.assertTrue(same(self.ast("If a dog is hungry then it eats."), self.ast("If a dog D is hungry, then D eats.")))

    def test_the_refers_back_to_one_thing(self):
        from fel import same
        self.assertTrue(same(self.ast("If a dog chases a cat, then the cat sleeps."),
                             self.ast("If a dog D chases a cat C, then C sleeps.")))

    def test_the_with_two_candidates_is_refused(self):
        with self.assertRaises(FLError):
            self.env.parse("If a dog chases a cat, then the animal sleeps.")

    def test_it_with_two_things_is_refused(self):
        self.assertEqual(self.code("If a dog chases a cat, then it sleeps."), "FEL_PRONOUN")

    def test_negated_adjective(self):
        self.assertEqual(self.ast("Rex is not hungry.")[0], "not")

    def test_types_still_checked(self):
        self.assertEqual(self.code("Every dog feeds a cat."), "FEL_SLOT_TYPE")

    def test_kind_rule(self):
        goal = "Every dog is a canid."
        steps = [{"rule": "kind", "vars": {"X": "dog"}, "statement": "X is a canid."},
                 {"rule": "generalize", "from": [1], "statement": "Every dog X, X is a canid."}]
        check_proof(self.env, {"steps": steps}, self.ast(goal), {}, set())
        bad = [{"rule": "kind", "vars": {"X": "animal"}, "statement": "X is a dog."}]
        with self.assertRaises(FLError):
            check_proof(self.env, {"steps": bad}, self.ast("Every animal X, X is a dog."), {}, set())

    def test_kind_rule_from_a_step(self):
        premise = "Tom is a cat."
        steps = [{"rule": "premise", "record": "p", "statement": premise},
                 {"rule": "kind", "from": [1], "statement": "Tom is an animal."}]
        check_proof(self.env, {"steps": steps}, self.ast("Tom is an animal."), {"p": self.ast(premise)}, set())


if __name__ == "__main__":
    unittest.main()
