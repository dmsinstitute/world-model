"""The spec is the world model WMFS_WM/. These tests keep it, its rendered view and the reference checker in step."""
import testcache  # noqa: F401  (keeps the checker's cache out of ~/.cache)
import re
import unittest
from pathlib import Path

import wmfs
import wmfs_spec
from wmfs import Checker

ROOT = Path(__file__).resolve().parent.parent
SPEC = ROOT / "WMFS_WM"


class Spec(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.checker = Checker(SPEC)
        cls.report = cls.checker.run()
        cls.terms = {r["term"] for r in cls.checker.records.values() if r["kind"] == "definition"}

    def test_the_spec_is_an_accepted_world_model(self):
        self.assertEqual(self.checker.errors, [])
        self.assertIsNotNone(self.report)

    def test_rendered_spec_is_current(self):
        self.assertEqual((ROOT / "WMFS.md").read_text(encoding="utf-8"), wmfs_spec.render(SPEC),
                         "WMFS.md is out of date: run python3 tools/wmfs_spec.py WMFS_WM --out WMFS.md")

    def test_every_error_code_is_specified_and_used(self):
        source = "".join(Path(wmfs.__file__).read_text(encoding="utf-8"))
        raised = set(re.findall(r'"(E_[A-Z]+)"', source))
        specified = {t[len("error: "):] for t in self.terms if t.startswith("error: ")}
        self.assertEqual(raised - specified, set(), "codes the checker raises that the spec does not define")
        self.assertEqual(specified - raised, set(), "codes the spec defines that the checker never raises")

    def test_every_field_is_specified(self):
        specified = set()
        for term in self.terms:
            if term.startswith("field: "):
                names = term[len("field: "):].split(" (")[0].partition(".")[2]
                specified.update(name.strip() for name in names.split(","))
        accepted = set().union(*wmfs.FIELDS.values()) | wmfs.STATUS_FIELDS | {"origin", "uses", "lean", "intervention", "release", "conditions", "regime"}
        self.assertEqual(accepted - specified, set(), "fields the checker accepts that the spec does not list")
        self.assertEqual(specified - accepted, set(), "fields the spec lists that the checker does not accept")


if __name__ == "__main__":
    unittest.main()
