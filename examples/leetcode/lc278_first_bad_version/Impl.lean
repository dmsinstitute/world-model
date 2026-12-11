import Spec

open FelSpec

structure MyRelease where
  latest : Int
  check : Int → Bool

-- O(log N) binary search for minimal bad version in [lo, hi].
def findLoop (r : MyRelease) (lo hi : Nat) : Nat :=
  if _h : lo < hi then
    let mid := (lo + hi) / 2
    if r.check (mid : Int) then findLoop r lo mid
    else findLoop r (mid + 1) hi
  else
    lo
termination_by hi - lo
decreasing_by
  all_goals omega

theorem findLoop_props (r : MyRelease)
    (hmono : ∀ v w : Int, (r.check v = true ∧ v ≤ w ∧ w ≤ r.latest) → r.check w = true)
    (lo hi : Nat) (hlo1 : 1 ≤ lo) (hle : lo ≤ hi) (hhi : (hi : Int) ≤ r.latest)
    (hbad_hi : r.check (hi : Int) = true)
    (hgood_below : ∀ v : Int, 1 ≤ v → v < (lo : Int) → r.check v ≠ true) :
    lo ≤ findLoop r lo hi ∧ findLoop r lo hi ≤ hi ∧ r.check ((findLoop r lo hi : Nat) : Int) = true ∧
      (∀ v : Int, 1 ≤ v → v < ((findLoop r lo hi : Nat) : Int) → r.check v ≠ true) := by
  rw [findLoop]
  by_cases hlt : lo < hi
  · simp only [dif_pos hlt]
    have hmid_lo : lo ≤ (lo + hi) / 2 := by omega
    have hmid_hi : (lo + hi) / 2 < hi := by omega
    cases hchk : r.check (((lo + hi) / 2 : Nat) : Int)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hbelow' : ∀ v : Int, 1 ≤ v → v < (((lo + hi) / 2 + 1 : Nat) : Int) → r.check v ≠ true := by
        intro v hv1 hvlt hvbad
        have hmid_bad := hmono v (((lo + hi) / 2 : Nat) : Int) ⟨hvbad, by omega, by omega⟩
        rw [hchk] at hmid_bad
        exact Bool.noConfusion hmid_bad
      have ih := findLoop_props r hmono ((lo + hi) / 2 + 1) hi (by omega) (by omega) hhi hbad_hi hbelow'
      rcases ih with ⟨h1, h2, h3, h4⟩
      exact ⟨by omega, h2, h3, h4⟩
    · simp only [↓reduceIte]
      have ih := findLoop_props r hmono lo ((lo + hi) / 2) hlo1 hmid_lo (by omega) hchk hgood_below
      rcases ih with ⟨h1, h2, h3, h4⟩
      exact ⟨h1, by omega, h3, h4⟩
  · simp only [dif_neg hlt]
    have heq : lo = hi := by omega
    subst heq
    exact ⟨Nat.le_refl _, Nat.le_refl _, hbad_hi, hgood_below⟩
termination_by hi - lo
decreasing_by
  all_goals omega

def firstBad (r : MyRelease) : Int :=
  if r.latest < 1 then 1 else (findLoop r 1 r.latest.toNat : Int)

def impl : Impl := {
  Release := MyRelease
  latest_of := fun r => r.latest
  is_bad := fun v r => r.check v = true
  first_bad := firstBad
}

theorem proof : Laws impl := {
  first_bad_fails := by
    intro r h
    rcases h with ⟨hm, hge1, hbad⟩
    dsimp [monotone, impl] at hm hge1 hbad ⊢
    have hlt1 : ¬(r.latest < 1) := by omega
    dsimp [firstBad]
    simp only [if_neg hlt1]
    have hhi_eq : (r.latest.toNat : Int) = r.latest := by omega
    have hprops := findLoop_props r hm 1 r.latest.toNat (Nat.le_refl 1) (by omega) (by omega)
      (by rw [hhi_eq]; exact hbad) (by intro v hv1 hvlt; omega)
    rcases hprops with ⟨h1, h2, h3, _⟩
    exact ⟨⟨by omega, by omega⟩, h3⟩
  first_bad_minimal := by
    intro r v h
    rcases h with ⟨hm, hge1, hbad, hv1, hvlt⟩
    dsimp [monotone, impl] at hm hge1 hbad hv1 hvlt ⊢
    have hlt1 : ¬(r.latest < 1) := by omega
    dsimp [firstBad] at hvlt
    simp only [if_neg hlt1] at hvlt
    have hhi_eq : (r.latest.toNat : Int) = r.latest := by omega
    have hprops := findLoop_props r hm 1 r.latest.toNat (Nat.le_refl 1) (by omega) (by omega)
      (by rw [hhi_eq]; exact hbad) (by intro x hx1 hxlt; omega)
    rcases hprops with ⟨_, _, _, hmin⟩
    exact hmin v hv1 hvlt
}
