import Spec

open FelSpec

def getEntry (a : Array Int) (i : Int) : Int :=
  if h : 0 ≤ i ∧ i.toNat < a.size then a[i.toNat] else 0

def scanJ (a : Array Int) (t : Int) (i j : Nat) : Option (Int × Int) :=
  if _h : j < a.size then
    if getEntry a (i : Int) + getEntry a (j : Int) == t then
      some ((i : Int), (j : Int))
    else
      scanJ a t i (j + 1)
  else
    none
termination_by a.size - j

def scanI (a : Array Int) (t : Int) (i : Nat) : Option (Int × Int) :=
  if _h : i < a.size then
    match scanJ a t i (i + 1) with
    | some p => some p
    | none => scanI a t (i + 1)
  else
    none
termination_by a.size - i

theorem scanJ_some (a : Array Int) (t : Int) (i j : Nat) (hij : i < j) (p : Int × Int)
    (hres : scanJ a t i j = some p) :
    p.1 ≥ 0 ∧ p.1 < p.2 ∧ p.2 < (a.size : Int) ∧ getEntry a p.1 + getEntry a p.2 = t := by
  rw [scanJ] at hres
  by_cases hlt : j < a.size
  · simp only [dif_pos hlt] at hres
    by_cases heq : getEntry a (i : Int) + getEntry a (j : Int) = t
    · have hbeq : (getEntry a (i : Int) + getEntry a (j : Int) == t) = true := beq_iff_eq.mpr heq
      simp only [hbeq, ↓reduceIte, Option.some.injEq] at hres
      subst hres
      exact ⟨by omega, by omega, by omega, heq⟩
    · have hbeq : (getEntry a (i : Int) + getEntry a (j : Int) == t) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hres
      exact scanJ_some a t i (j + 1) (by omega) p hres
  · simp only [dif_neg hlt] at hres
    contradiction
termination_by a.size - j

theorem scanJ_none_means_no_match (a : Array Int) (t : Int) (i j : Nat)
    (hres : scanJ a t i j = none) :
    ∀ k : Nat, j ≤ k → k < a.size → getEntry a (i : Int) + getEntry a (k : Int) ≠ t := by
  intro k hjk hklt
  rw [scanJ] at hres
  have hlt : j < a.size := by omega
  simp only [dif_pos hlt] at hres
  by_cases heq : getEntry a (i : Int) + getEntry a (j : Int) = t
  · have hbeq : (getEntry a (i : Int) + getEntry a (j : Int) == t) = true := beq_iff_eq.mpr heq
    simp only [hbeq, ↓reduceIte] at hres
    contradiction
  · have hbeq : (getEntry a (i : Int) + getEntry a (j : Int) == t) = false := beq_false_of_ne heq
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hres
    by_cases hkj : k = j
    · subst hkj; exact heq
    · exact scanJ_none_means_no_match a t i (j + 1) hres k (by omega) hklt
termination_by a.size - j

theorem scanI_some (a : Array Int) (t : Int) (i : Nat) (p : Int × Int)
    (hres : scanI a t i = some p) :
    p.1 ≥ 0 ∧ p.1 < p.2 ∧ p.2 < (a.size : Int) ∧ getEntry a p.1 + getEntry a p.2 = t := by
  rw [scanI] at hres
  by_cases hlt : i < a.size
  · simp only [dif_pos hlt] at hres
    cases hj : scanJ a t i (i + 1) with
    | some q =>
      simp only [hj, Option.some.injEq] at hres
      subst hres
      exact scanJ_some a t i (i + 1) (by omega) q hj
    | none =>
      simp only [hj] at hres
      exact scanI_some a t (i + 1) p hres
  · simp only [dif_neg hlt] at hres
    contradiction
termination_by a.size - i

theorem scanI_complete (a : Array Int) (t : Int) (i : Nat)
    (u v : Nat) (hiu : i ≤ u) (huv : u < v) (hv : v < a.size)
    (hsum : getEntry a (u : Int) + getEntry a (v : Int) = t) :
    ∃ p, scanI a t i = some p := by
  have hlt : i < a.size := by omega
  rw [scanI]
  simp only [dif_pos hlt]
  cases hj : scanJ a t i (i + 1) with
  | some q => exact ⟨q, rfl⟩
  | none =>
    by_cases hiu_eq : i = u
    · subst hiu_eq
      exact False.elim (scanJ_none_means_no_match a t i (i + 1) hj v (by omega) hv hsum)
    · exact scanI_complete a t (i + 1) u v (by omega) huv hv hsum
termination_by a.size - i

def twoSum (a : Array Int) (t : Int) : Int × Int :=
  match scanI a t 0 with
  | some p => p
  | none => (-1, -1)

def impl : Impl := {
  Array := Array Int
  Pair := Int × Int
  length_of := fun a => (a.size : Int)
  entry_of := getEntry
  first_of := fun p => p.1
  second_of := fun p => p.2
  solve := twoSum
}

theorem proof : Laws impl := {
  two_sum_sound := by
    intro a t hreach
    rcases hreach with ⟨i, j, hi0, hij, hjlt, hsum⟩
    dsimp [impl] at hi0 hij hjlt hsum ⊢
    have hi_eq : (i.toNat : Int) = i := by omega
    have hj_eq : (j.toNat : Int) = j := by omega
    have hsum' : getEntry a (i.toNat : Int) + getEntry a (j.toNat : Int) = t := by
      rw [hi_eq, hj_eq]; exact hsum
    rcases scanI_complete a t 0 i.toNat j.toNat (Nat.zero_le _) (by omega) (by omega) hsum' with ⟨p, hp⟩
    dsimp [twoSum]
    rw [hp]
    exact scanI_some a t 0 p hp
}
