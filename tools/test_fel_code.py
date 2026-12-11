import testcache  # noqa: F401
import json
import shutil
import tempfile
import unittest
from pathlib import Path

import fel_code
from gate import Gate
from wmfs import Checker, main

VAULT_PROPOSALS = [
    {"kind": "definition", "term": "vault", "text": "A vault is a kind of object."},
    {"kind": "definition", "term": "credit", "text": "A credit is a kind of ratio."},
    {"kind": "definition", "term": "balance_of", "text": "The balance of a vault V is a credit.",
     "slots": [{"name": "V", "type": "vault"}]},
    {"kind": "definition", "term": "solvent", "text": "A vault V is solvent means the balance of V is at least 0.",
     "slots": [{"name": "V", "type": "vault"}]},
    {"kind": "definition", "term": "withdraw", "text": "The withdraw of a vault V by a credit C is a vault.",
     "slots": [{"name": "V", "type": "vault"}, {"name": "C", "type": "credit"}]},
    {"kind": "definition", "term": "deposit", "text": "The deposit of a vault V by a credit C is a vault.",
     "slots": [{"name": "V", "type": "vault"}, {"name": "C", "type": "credit"}]},
    {"kind": "definition", "term": "preserves_solvency", "subkind": "assumption",
     "text": "Every vault V, every credit C, if V is solvent and C is at least 0 then the withdraw of V by C is solvent."},
    {"kind": "definition", "term": "deposit_adds", "subkind": "assumption",
     "text": "Every vault V, every credit C, if C is at least 0 then the balance of the deposit of V by C is the sum of the balance of V and C."},
    {"kind": "definition", "term": "withdraw_bounded", "subkind": "assumption",
     "text": "Every vault V, every credit C, if V is solvent and C is at least 0 then the balance of the withdraw of V by C is at most the balance of V."},
]

GOOD_LEAN_IMPL = """import Spec

open FelSpec

structure MyVault where
  bal : Int
  deriving Repr, DecidableEq

def impl : Impl := {
  Vault := MyVault
  balance_of := fun v => v.bal
  withdraw := fun v c =>
    if 0 <= c ∧ c <= v.bal then { bal := v.bal - c } else v
  deposit := fun v c => { bal := v.bal + c }
}

theorem proof : Laws impl := {
  preserves_solvency := by
    intro v c h
    rcases h with ⟨hv, hc⟩
    dsimp [solvent, impl] at *
    by_cases hok : (0 ≤ c ∧ c ≤ v.bal) <;> simp [hok] <;> omega
  deposit_adds := by
    intro v c _hc
    dsimp [impl]
  withdraw_bounded := by
    intro v c h
    rcases h with ⟨hv, hc⟩
    dsimp [solvent, impl] at *
    by_cases hok : (0 ≤ c ∧ c ≤ v.bal) <;> simp [hok] <;> omega
}
"""

BUGGY_LEAN_IMPL = """import Spec

open FelSpec

structure MyVault where
  bal : Int

def impl : Impl := {
  Vault := MyVault
  balance_of := fun v => v.bal
  withdraw := fun v c => { bal := v.bal - c }  -- BUG: allows overdraft!
  deposit := fun v c => { bal := v.bal + c }
}

theorem proof : Laws impl := {
  preserves_solvency := by
    intro v c h
    rcases h with ⟨hv, hc⟩
    dsimp [solvent, impl] at *
    omega
  deposit_adds := by
    intro v c _hc
    dsimp [impl]
  withdraw_bounded := by
    intro v c h
    rcases h with ⟨hv, hc⟩
    dsimp [solvent, impl] at *
    omega
}
"""

CHEATING_LEAN_IMPL = """import Spec

open FelSpec

def impl : Impl := {
  Vault := Int
  balance_of := fun v => v
  withdraw := fun v c => v - c
  deposit := fun v c => v + c
}

theorem proof : Laws impl := by
  sorry
"""


class FelCodeBackendsTest(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.tmp)
        self.wm = self.tmp / "vault_wm"
        (self.wm / "definitions").mkdir(parents=True)
        (self.wm / "wmfs.json").write_text(json.dumps({"format": "0.1", "name": "vault", "owner": "dms"}))
        for name in ("hypotheses.jsonl", "observations.jsonl", "archived-ids.txt"):
            (self.wm / name).write_text("")
        _, problems = Gate(self.wm).add(VAULT_PROPOSALS)
        self.assertEqual(problems, [])
        self.checker = Checker(self.wm)
        self.assertIsNotNone(self.checker.run(), self.checker.errors)
        self.spec = fel_code.SoftwareSpec.from_checker(self.checker)

    def test_shared_ir_extracts_types_ops_preds_and_laws(self):
        self.assertEqual([t.fel_name for t in self.spec.domain_types()], ["vault"])
        self.assertEqual([t.fel_name for t in self.spec.quantity_types()], ["credit"])
        self.assertEqual({o.term for o in self.spec.ops}, {"balance_of", "withdraw", "deposit"})
        self.assertEqual([p.term for p in self.spec.preds], ["solvent"])
        self.assertEqual(
            {l.term for l in self.spec.laws},
            {"preserves_solvency", "deposit_adds", "withdraw_bounded"},
        )

    def test_lean_backend_emits_clean_standalone_spec(self):
        src = fel_code.get_backend("lean").emit_spec(self.spec)
        self.assertIn(f"FEL-SPEC-SHA256: {self.spec.spec_sha256}", src)
        self.assertIn("structure Impl where", src)
        self.assertIn("Vault : Type", src)
        self.assertIn("withdraw : Vault → Int → Vault", src)
        self.assertIn("def solvent (impl : Impl) (V : impl.Vault) : Prop :=", src)
        self.assertIn("structure Laws (impl : Impl) : Prop where", src)
        self.assertIn("preserves_solvency :", src)
        self.assertIn("deposit_adds :", src)
        self.assertIn("withdraw_bounded :", src)

    def test_bend_backend_emits_idiomatic_laws_bend(self):
        src = fel_code.get_backend("bend").emit_spec(self.spec)
        self.assertIn(f"# FEL-SPEC-SHA256: {self.spec.spec_sha256}", src)
        self.assertIn("import Base", src)
        self.assertIn("import ./Impl.bend as Impl", src)
        self.assertIn("def solvent(+V: Impl.Vault) -> Bool:", src)
        self.assertIn("law preserves_solvency:", src)
        self.assertIn("for +V: Impl.Vault", src)
        self.assertIn("for +C: Nat", src)
        self.assertIn("law deposit_adds:", src)
        self.assertIn("{Impl.balance_of(Impl.deposit(V, C)) == Nat.add(Impl.balance_of(V), C) : Nat}", src)
        self.assertIn("law withdraw_bounded:", src)

    def test_lean_verifies_valid_impl_and_rejects_buggy_cheating_and_tampered_spec(self):
        backend = fel_code.get_backend("lean")
        spec_file = self.tmp / "Spec.lean"
        spec_file.write_text(backend.emit_spec(self.spec), encoding="utf-8")

        good = self.tmp / "GoodImpl.lean"
        good.write_text(GOOD_LEAN_IMPL, encoding="utf-8")
        res_good = backend.verify(self.spec, good, spec_path=spec_file)
        if not res_good.ran:
            self.skipTest(res_good.problem or "lean not available")
        self.assertTrue(res_good.ok, res_good.errors)
        self.assertTrue(set(res_good.axioms).issubset(fel_code.STANDARD_LEAN_AXIOMS))

        buggy = self.tmp / "BuggyImpl.lean"
        buggy.write_text(BUGGY_LEAN_IMPL, encoding="utf-8")
        res_buggy = backend.verify(self.spec, buggy, spec_path=spec_file)
        self.assertTrue(res_buggy.ran)
        self.assertFalse(res_buggy.ok)

        cheating = self.tmp / "CheatImpl.lean"
        cheating.write_text(CHEATING_LEAN_IMPL, encoding="utf-8")
        res_cheat = backend.verify(self.spec, cheating, spec_path=spec_file)
        self.assertFalse(res_cheat.ok)
        self.assertTrue(any("E_FORBIDDEN_TOKEN" in e for e in res_cheat.errors))

        # Tampering with Spec.lean must be caught immediately
        spec_file.write_text(backend.emit_spec(self.spec) + "\n-- weakened\n", encoding="utf-8")
        res_tampered = backend.verify(self.spec, good, spec_path=spec_file)
        self.assertFalse(res_tampered.ok)
        self.assertTrue(any("E_SPEC_MISMATCH" in e for e in res_tampered.errors))

    def test_bend_tamper_and_forbidden_token_detection(self):
        backend = fel_code.get_backend("bend")
        laws_file = self.tmp / "LAWS.bend"
        laws_file.write_text(backend.emit_spec(self.spec), encoding="utf-8")

        cheat = self.tmp / "PROOF.bend"
        cheat.write_text("def preserves_solvency(V, C, h0): sorry\n", encoding="utf-8")
        res_cheat = backend.verify(self.spec, cheat, spec_path=laws_file)
        self.assertFalse(res_cheat.ok)
        self.assertTrue(any("E_FORBIDDEN_TOKEN" in e for e in res_cheat.errors))

        laws_file.write_text("# tampered\n", encoding="utf-8")
        clean_proof = self.tmp / "CLEAN_PROOF.bend"
        clean_proof.write_text(backend.emit_scaffold(self.spec), encoding="utf-8")
        res_tampered = backend.verify(self.spec, clean_proof, spec_path=laws_file)
        self.assertFalse(res_tampered.ok)
        self.assertTrue(any("E_SPEC_MISMATCH" in e for e in res_tampered.errors))

    def test_cli_both_backends_and_verify(self):
        out_dir = self.tmp / "out"
        rc = main(["code", str(self.wm), "--backend", "both", "--out-dir", str(out_dir), "--scaffold"])
        self.assertEqual(rc, 0)
        self.assertTrue((out_dir / "Spec.lean").is_file())
        self.assertTrue((out_dir / "Impl.lean").is_file())
        self.assertTrue((out_dir / "LAWS.bend").is_file())
        self.assertTrue((out_dir / "PROOF.bend").is_file())

        good = self.tmp / "CliGood.lean"
        good.write_text(GOOD_LEAN_IMPL, encoding="utf-8")
        rc_verify = main([
            "code", str(self.wm), "--backend", "lean",
            "--spec-file", str(out_dir / "Spec.lean"),
            "--verify", str(good),
        ])
        self.assertEqual(rc_verify, 0)


class LeetCodeBenchmarksTest(unittest.TestCase):
    LEETCODE_ROOT = Path(__file__).resolve().parent.parent / "examples" / "leetcode"
    BENCHMARKS = (
        "lc70_climbing_stairs",
        "lc704_binary_search",
        "lc278_first_bad_version",
        "lc1_two_sum",
        "lc88_merge_sorted",
    )

    def test_all_leetcode_examples_match_specs_and_verify(self):
        lean = fel_code.get_backend("lean")
        bend = fel_code.get_backend("bend")
        for name in self.BENCHMARKS:
            with self.subTest(problem=name):
                folder = self.LEETCODE_ROOT / name
                checker = Checker(folder)
                self.assertIsNotNone(checker.run(), f"{name}: {checker.errors}")
                spec = fel_code.SoftwareSpec.from_checker(checker)

                lean_spec_path = folder / "Spec.lean"
                bend_spec_path = folder / "LAWS.bend"
                impl_path = folder / "Impl.lean"

                self.assertEqual(lean_spec_path.read_text(encoding="utf-8"), lean.emit_spec(spec))
                self.assertEqual(bend_spec_path.read_text(encoding="utf-8"), bend.emit_spec(spec))
                self.assertIn(spec.spec_sha256, lean_spec_path.read_text(encoding="utf-8"))
                self.assertIn(spec.spec_sha256, bend_spec_path.read_text(encoding="utf-8"))

                res = lean.verify(spec, impl_path, spec_path=lean_spec_path)
                if not res.ran:
                    self.skipTest(res.problem or "lean not available")
                self.assertTrue(res.ok, f"{name} failed verification: {res.errors}")
                self.assertTrue(set(res.axioms).issubset(fel_code.STANDARD_LEAN_AXIOMS))

    def test_leetcode_buggy_implementations_are_rejected(self):
        lean = fel_code.get_backend("lean")
        tmp = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, tmp)

        buggy_cases = [
            (
                "lc70_climbing_stairs",
                """import Spec
open FelSpec
def impl : Impl := { ways := fun _ => 0 }
theorem proof : Laws impl := {
  base_zero := by dsimp [impl]; omega
  base_one := by dsimp [impl]; omega
  recurrence := by intro n _; dsimp [impl]; omega
}
""",
            ),
            (
                "lc704_binary_search",
                """import Spec
open FelSpec
def impl : Impl := {
  Array := Array Int
  length_of := fun a => (a.size : Int)
  entry_of := fun a i => if h : 0 ≤ i ∧ i.toNat < a.size then a[i.toNat] else 0
  search := fun _ _ => -1  -- BUG: always reports not found (fails completeness)
}
theorem proof : Laws impl := {
  found_valid := by intro a t h; rcases h with ⟨_, hge⟩; dsimp [impl] at hge; omega
  complete := by intro a t i h; dsimp [impl]; omega
}
""",
            ),
            (
                "lc278_first_bad_version",
                """import Spec
open FelSpec
structure R where
  latest : Int
  check : Int → Bool
def impl : Impl := {
  Release := R
  latest_of := fun r => r.latest
  is_bad := fun v r => r.check v = true
  first_bad := fun r => r.latest  -- BUG: returns latest instead of first bad (fails minimality)
}
theorem proof : Laws impl := {
  first_bad_fails := by
    intro r h; rcases h with ⟨_, h1, hb⟩; dsimp [impl] at *; exact ⟨⟨by omega, by omega⟩, hb⟩
  first_bad_minimal := by
    intro r v h; dsimp [impl] at *; omega
}
""",
            ),
            (
                "lc1_two_sum",
                """import Spec
open FelSpec
def impl : Impl := {
  Array := Array Int
  Pair := Int × Int
  length_of := fun a => (a.size : Int)
  entry_of := fun a i => if h : 0 ≤ i ∧ i.toNat < a.size then a[i.toNat] else 0
  first_of := fun p => p.1
  second_of := fun p => p.2
  solve := fun _ _ => (0, 0)  -- BUG: returns duplicate index (0, 0) violating i < j
}
theorem proof : Laws impl := {
  two_sum_sound := by intro a t h; dsimp [impl]; omega
}
""",
            ),
            (
                "lc88_merge_sorted",
                """import Spec
open FelSpec
def impl : Impl := {
  Array := List Int
  length_of := fun xs => (xs.length : Int)
  entry_of := fun xs i => if h : 0 ≤ i ∧ i.toNat < xs.length then xs[i.toNat] else 0
  merge := fun a b => a ++ b  -- BUG: concatenates without merging (violates merge_sorted)
}
theorem proof : Laws impl := {
  merge_length := by intro (a : List Int) (b : List Int); dsimp [impl]; simp; omega
  merge_sorted := by intro (a : List Int) (b : List Int) h; dsimp [impl, sorted] at *; omega
  merge_preserves_left := by intro (a : List Int) (b : List Int) v h; dsimp [impl, contains] at *; omega
  merge_preserves_right := by intro (a : List Int) (b : List Int) v h; dsimp [impl, contains] at *; omega
  merge_no_hallucination := by intro (a : List Int) (b : List Int) v h; dsimp [impl, contains] at *; omega
}
""",
            ),
        ]

        for name, code in buggy_cases:
            with self.subTest(buggy=name):
                folder = self.LEETCODE_ROOT / name
                checker = Checker(folder)
                self.assertIsNotNone(checker.run(), checker.errors)
                spec = fel_code.SoftwareSpec.from_checker(checker)
                bad_file = tmp / f"{name}_buggy.lean"
                bad_file.write_text(code, encoding="utf-8")
                res = lean.verify(spec, bad_file, spec_path=folder / "Spec.lean")
                if not res.ran:
                    self.skipTest(res.problem or "lean not available")
                self.assertFalse(res.ok, f"buggy {name} was unexpectedly verified!")


class EscrowPolicyBenchmarkTest(unittest.TestCase):
    ESCROW_DIR = Path(__file__).resolve().parent.parent / "examples" / "escrow"

    def test_escrow_matches_lean_and_bend_specs_and_rejects_dispute_bug(self):
        lean = fel_code.get_backend("lean")
        bend = fel_code.get_backend("bend")
        checker = Checker(self.ESCROW_DIR)
        self.assertIsNotNone(checker.run(), checker.errors)
        spec = fel_code.SoftwareSpec.from_checker(checker)

        lean_spec = self.ESCROW_DIR / "Spec.lean"
        bend_spec = self.ESCROW_DIR / "LAWS.bend"
        self.assertEqual(lean_spec.read_text(encoding="utf-8"), lean.emit_spec(spec))
        self.assertEqual(bend_spec.read_text(encoding="utf-8"), bend.emit_spec(spec))

        res = lean.verify(spec, self.ESCROW_DIR / "Impl.lean", spec_path=lean_spec)
        if not res.ran:
            self.skipTest(res.problem or "lean not available")
        self.assertTrue(res.ok, res.errors)
        self.assertTrue(set(res.axioms).issubset(fel_code.STANDARD_LEAN_AXIOMS))

        # Buggy implementation that forgets to check `disputed` must be rejected
        tmp = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, tmp)
        buggy = tmp / "BuggyEscrow.lean"
        buggy.write_text(
            """import Spec
open FelSpec
structure MyEscrow where
  deposit : Int
  released : Int
  deadline : Int
  approved : Bool
  disputed : Bool
  settled : Bool
def impl : Impl := {
  Escrow := MyEscrow
  deposit_of := fun e => e.deposit
  released_of := fun e => e.released
  deadline_of := fun e => e.deadline
  approved := fun e => e.approved = true
  disputed := fun e => e.disputed = true
  settled := fun e => e.settled = true
  release := fun e t m =>
    if e.approved = true ∧ e.settled = false ∧ t ≤ e.deadline ∧ 0 ≤ m ∧ e.released + m ≤ e.deposit then
      { e with released := e.released + m }
    else e
}
theorem proof : Laws impl := {
  expired_blocks_release := by intro (e : MyEscrow) t m h; dsimp [impl] at *; split <;> omega
  valid_release_pays := by intro (e : MyEscrow) t m h; dsimp [impl] at *; split <;> omega
  never_exceeds_deposit := by intro (e : MyEscrow) t m h; dsimp [impl] at *; split <;> omega
  no_double_release := by intro (e : MyEscrow) t m h; dsimp [impl] at *; split <;> omega
  dispute_blocks_release := by intro (e : MyEscrow) t m h; dsimp [impl] at *; split <;> omega
}
""",
            encoding="utf-8",
        )
        res_bad = lean.verify(spec, buggy, spec_path=lean_spec)
        self.assertFalse(res_bad.ok, "escrow implementation ignoring disputes should be rejected")


class DoubleEntryLedgerBenchmarkTest(unittest.TestCase):
    LEDGER_DIR = Path(__file__).resolve().parent.parent / "examples" / "ledger"

    def test_ledger_matches_lean_and_bend_specs_and_rejects_self_transfer_mint_bug(self):
        lean = fel_code.get_backend("lean")
        bend = fel_code.get_backend("bend")
        checker = Checker(self.LEDGER_DIR)
        self.assertIsNotNone(checker.run(), checker.errors)
        spec = fel_code.SoftwareSpec.from_checker(checker)

        lean_spec = self.LEDGER_DIR / "Spec.lean"
        bend_spec = self.LEDGER_DIR / "LAWS.bend"
        self.assertEqual(lean_spec.read_text(encoding="utf-8"), lean.emit_spec(spec))
        self.assertEqual(bend_spec.read_text(encoding="utf-8"), bend.emit_spec(spec))

        res = lean.verify(spec, self.LEDGER_DIR / "Impl.lean", spec_path=lean_spec)
        if not res.ran:
            self.skipTest(res.problem or "lean not available")
        self.assertTrue(res.ok, res.errors)
        self.assertTrue(set(res.axioms).issubset(fel_code.STANDARD_LEAN_AXIOMS))

        # Classic real-world bug: crediting receiver from pre-debit snapshot mints money on S = R!
        tmp = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, tmp)
        buggy = tmp / "BuggyLedger.lean"
        buggy.write_text(
            """import Spec
open FelSpec
def setBal (f : Nat → Int) (k : Nat) (v : Int) : Nat → Int := fun q => if q = k then v else f q
structure L where
  bal : Nat → Int
  tot : Int
  frz : Nat → Bool
def impl : Impl := {
  Ledger := L
  Account := Nat
  balance_of := fun a l => l.bal a
  total_of := fun l => l.tot
  frozen := fun a l => l.frz a = true
  transfer := fun l s r m =>
    if l.frz s = false ∧ 0 ≤ m ∧ m ≤ l.bal s then
      let b1 := setBal l.bal s (l.bal s - m)
      let b2 := setBal b1 r (l.bal r + m)  -- BUG: on s = r overwrites debit with +m!
      { l with bal := b2 }
    else l
}
theorem proof : Laws impl := {
  overdraft_blocked := by intro (l : L) (s : Nat) (r : Nat) m h; dsimp [impl] at *; omega
  valid_transfer_debits_and_credits := by intro (l : L) (s : Nat) (r : Nat) m h; dsimp [impl] at *; omega
  self_transfer_noop := by intro (l : L) (s : Nat) m; dsimp [impl, setBal]; split <;> simp <;> omega
  frozen_sender_blocked := by intro (l : L) (s : Nat) (r : Nat) m h; dsimp [impl] at *; omega
  conservation_of_supply := by intro (l : L) (s : Nat) (r : Nat) m; dsimp [impl]; split <;> rfl
  preserves_solvency := by intro (l : L) (s : Nat) (r : Nat) m h; dsimp [impl, solvent] at *; omega
  frame_other_accounts := by intro (l : L) (s : Nat) (r : Nat) (k : Nat) m h; dsimp [impl] at *; omega
}
""",
            encoding="utf-8",
        )
        res_bad = lean.verify(spec, buggy, spec_path=lean_spec)
        self.assertFalse(res_bad.ok, "ledger with self-transfer money-minting bug should be rejected")


class BendLiveVerificationTest(unittest.TestCase):
    EXAMPLES_ROOT = Path(__file__).resolve().parent.parent / "examples"

    def test_bend_live_verifies_vault_and_lc70_and_rejects_buggy_impl(self):
        bend = fel_code.get_backend("bend")
        for rel in ("vault", "leetcode/lc70_climbing_stairs"):
            with self.subTest(example=rel):
                folder = self.EXAMPLES_ROOT / rel
                checker = Checker(folder)
                self.assertIsNotNone(checker.run(), checker.errors)
                spec = fel_code.SoftwareSpec.from_checker(checker)
                laws_path = folder / "LAWS.bend"
                proof_path = folder / "PROOF.bend"
                self.assertEqual(laws_path.read_text(encoding="utf-8"), bend.emit_spec(spec))
                res = bend.verify(spec, proof_path, spec_path=laws_path)
                if not res.ran:
                    self.skipTest(res.problem or "bend not installed")
                self.assertTrue(res.ok, f"{rel} failed Bend verification: {res.errors}")

        # Verify that a buggy Impl.bend (ways(0) = 0) is rejected by the real bend binary
        lc70 = self.EXAMPLES_ROOT / "leetcode" / "lc70_climbing_stairs"
        checker = Checker(lc70)
        self.assertIsNotNone(checker.run(), checker.errors)
        spec = fel_code.SoftwareSpec.from_checker(checker)
        tmp = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, tmp)
        (tmp / "LAWS.bend").write_text(bend.emit_spec(spec), encoding="utf-8")
        (tmp / "Impl.bend").write_text("import Base\ndef ways(+N: Nat) -> Nat:\n  0n\n", encoding="utf-8")
        (tmp / "PROOF.bend").write_text(
            "import Base\nimport ./Impl.bend as Impl\nimport ./LAWS.bend as Laws\n"
            "def Laws.base_zero():\n  {==}\ndef Laws.base_one():\n  {==}\n"
            "def Laws.recurrence(N, h0):\n  {==}\n",
            encoding="utf-8",
        )
        res_bad = bend.verify(spec, tmp / "PROOF.bend", spec_path=tmp / "LAWS.bend")
        if not res_bad.ran:
            self.skipTest(res_bad.problem or "bend not installed")
        self.assertFalse(res_bad.ok, "buggy Bend Impl.bend should be rejected")


class DeterminismTest(unittest.TestCase):
    EXAMPLES_ROOT = Path(__file__).resolve().parent.parent / "examples"

    def test_same_fel_produces_identical_lean_and_bend_across_runs_and_file_order(self):
        lean = fel_code.get_backend("lean")
        bend = fel_code.get_backend("bend")
        for rel in ("vault", "ledger"):
            folder = self.EXAMPLES_ROOT / rel
            c1 = Checker(folder)
            self.assertIsNotNone(c1.run(), c1.errors)
            s1 = fel_code.SoftwareSpec.from_checker(c1)
            lean1, bend1 = lean.emit_spec(s1), bend.emit_spec(s1)

            c2 = Checker(folder)
            self.assertIsNotNone(c2.run(), c2.errors)
            s2 = fel_code.SoftwareSpec.from_checker(c2)
            self.assertEqual(s1.spec_sha256, s2.spec_sha256)
            self.assertEqual(lean1, lean.emit_spec(s2))
            self.assertEqual(bend1, bend.emit_spec(s2))
            self.assertEqual(lean.emit_scaffold(s1), lean.emit_scaffold(s2))
            self.assertEqual(bend.emit_scaffold(s1), bend.emit_scaffold(s2))

            # Reversing JSONL line order while keeping author/timestamp intact must not change output
            tmp = Path(tempfile.mkdtemp())
            self.addCleanup(shutil.rmtree, tmp)
            copy_dir = tmp / rel
            shutil.copytree(folder, copy_dir)
            for jfile in copy_dir.rglob("*.jsonl"):
                lines = [ln for ln in jfile.read_text(encoding="utf-8").splitlines() if ln.strip()]
                jfile.write_text("\n".join(reversed(lines)) + ("\n" if lines else ""), encoding="utf-8")
            c3 = Checker(copy_dir)
            self.assertIsNotNone(c3.run(), c3.errors)
            s3 = fel_code.SoftwareSpec.from_checker(c3)
            self.assertEqual(s1.spec_sha256, s3.spec_sha256)
            self.assertEqual(lean1, lean.emit_spec(s3))
            self.assertEqual(bend1, bend.emit_spec(s3))

    def test_canonical_fel_minimal_units_and_same_ast_to_same_lean_and_bend(self):
        import fel
        from fractions import Fraction

        # Minimal units: 1000 ms -> 1 s, 1 ms stays 1 ms (not 0.001 s)
        self.assertEqual(fel.format_quantity(Fraction(1), fel.TIME), "1 s")
        self.assertEqual(fel.format_quantity(Fraction(1, 1000), fel.TIME), "1 ms")
        self.assertEqual(fel.format_quantity(Fraction(1500, 1000), fel.TIME), "1.5 s")
        self.assertEqual(fel.format_quantity(Fraction(500, 1000), fel.TIME), "500 ms")
        self.assertEqual(fel.format_quantity(Fraction(0), fel.TIME), "0 s")
        self.assertEqual(fel.format_quantity(Fraction(10**8), fel.RESISTANCE), "100 Mohm")
        self.assertEqual(fel.format_quantity(Fraction(200, 10**12), fel.CAPACITANCE), "200 pF")

        # Two surface-different FEL folders with identical ASTs -> exact same canonical FEL -> exact same Lean + Bend
        def make_timer_wm(root: Path, var_name: str, one_sec_lit: str, two_sec_lit: str, comma: str) -> Path:
            (root / "definitions").mkdir(parents=True)
            (root / "wmfs.json").write_text(json.dumps({"format": "0.1", "name": "timer", "owner": "david"}))
            for fname in ("hypotheses.jsonl", "observations.jsonl", "archived-ids.txt"):
                (root / fname).write_text("")
            _, problems = Gate(root).add([
                {"kind": "definition", "term": "timer", "text": "A timer is a kind of object."},
                {"kind": "definition", "term": "timeout",
                 "slots": [{"name": "T", "type": "timer"}],
                 "text": "The timeout of a timer T is a time."},
                {"kind": "definition", "term": "tick",
                 "slots": [{"name": "T", "type": "timer"}],
                 "text": "The tick of a timer T is a time."},
                {
                    "kind": "definition", "subkind": "assumption", "term": "min_timeout",
                    "text": (
                        f"Every timer {var_name}, if the tick of {var_name} is at least {one_sec_lit}{comma} "
                        f"then the timeout of {var_name} is at least {two_sec_lit}."
                    ),
                },
            ])
            self.assertEqual(problems, [])
            return root

        tmp = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, tmp)
        w1 = make_timer_wm(tmp / "v1", "A", "1000 ms", "2000 ms", "")
        w2 = make_timer_wm(tmp / "v2", "B", "1 s", "2 s", ",")

        c1, c2 = Checker(w1), Checker(w2)
        self.assertIsNotNone(c1.run(), c1.errors)
        self.assertIsNotNone(c2.run(), c2.errors)

        # Also verify 0.001 s and 1 ms canonicalize identically to "1 ms" (not "0.001 s")
        env = c1.fel_environment(list(c1.records.values())[-1]["at"])
        p_ms = env.parse("Every timer X, the tick of X is at least 1 ms.")
        p_sec = env.parse("Every timer Y, the tick of Y is at least 0.001 s.")
        self.assertEqual(
            fel.canonical_fel(env, p_ms.ast),
            "Every timer V1, the tick of V1 is at least 1 ms.",
        )
        self.assertEqual(fel.canonical_fel(env, p_ms.ast), fel.canonical_fel(env, p_sec.ast))

        s1 = fel_code.SoftwareSpec.from_checker(c1, canonical=True)
        s2 = fel_code.SoftwareSpec.from_checker(c2, canonical=True)
        expected_canon = "Every timer V1, if the tick of V1 is at least 1 s, then the timeout of V1 is at least 2 s."
        self.assertEqual(s1.laws[0].text, expected_canon)
        self.assertEqual(s2.laws[0].text, expected_canon)
        self.assertEqual(s1.spec_sha256, s2.spec_sha256)

        lean = fel_code.get_backend("lean")
        bend = fel_code.get_backend("bend")
        self.assertEqual(lean.emit_spec(s1), lean.emit_spec(s2))
        self.assertEqual(bend.emit_spec(s1), bend.emit_spec(s2))


if __name__ == "__main__":
    unittest.main()
