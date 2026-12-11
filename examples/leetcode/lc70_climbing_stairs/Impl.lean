import Spec

open FelSpec

-- O(N) iterative DP for LC 70: Climbing Stairs.
def fibPair : Nat → Int × Int
  | 0 => (1, 1)
  | n + 1 =>
    let p := fibPair n
    (p.2, p.1 + p.2)

def climbNat (n : Nat) : Int := (fibPair n).1

theorem climbNat_step (n : Nat) : climbNat (n + 2) = climbNat (n + 1) + climbNat n := by
  simp [climbNat, fibPair]
  omega

def climb (n : Int) : Int :=
  if n < 0 then 0 else climbNat n.toNat

def impl : Impl := {
  ways := climb
}

theorem proof : Laws impl := {
  base_zero := by
    decide
  base_one := by
    decide
  recurrence := by
    intro n hn
    dsimp [impl, climb]
    have h0 : ¬(n < 0) := by omega
    have h1 : ¬(n - 1 < 0) := by omega
    have h2 : ¬(n - 2 < 0) := by omega
    simp only [h0, h1, h2, ↓reduceIte]
    have hm : n.toNat = (n - 2).toNat + 2 := by omega
    have hm1 : (n - 1).toNat = (n - 2).toNat + 1 := by omega
    rw [hm, hm1]
    exact climbNat_step (n - 2).toNat
}
