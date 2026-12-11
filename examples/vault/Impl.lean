import Spec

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
