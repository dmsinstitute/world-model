import Spec

open FelSpec

def getEntry (a : Array Int) (i : Int) : Int :=
  if h : 0 ≤ i ∧ i.toNat < a.size then a[i.toNat] else 0

-- O(log N) binary search on half-open interval [lo, hi).
def bsearchLoop (a : Array Int) (target : Int) (lo hi : Nat) : Int :=
  if _h : lo < hi then
    let mid := (lo + hi) / 2
    let v := getEntry a (mid : Int)
    if v == target then (mid : Int)
    else if v < target then bsearchLoop a target (mid + 1) hi
    else bsearchLoop a target lo mid
  else
    -1
termination_by hi - lo
decreasing_by
  all_goals omega

def bsearch (a : Array Int) (target : Int) : Int :=
  bsearchLoop a target 0 a.size

theorem bsearchLoop_sound (a : Array Int) (target : Int) (lo hi : Nat)
    (hhi : hi ≤ a.size) :
    bsearchLoop a target lo hi ≥ 0 →
      bsearchLoop a target lo hi < (a.size : Int) ∧ getEntry a (bsearchLoop a target lo hi) = target := by
  rw [bsearchLoop]
  by_cases hlt : lo < hi
  · simp only [dif_pos hlt]
    have hmid_lt : (lo + hi) / 2 < hi := by omega
    by_cases heq : getEntry a (((lo + hi) / 2 : Nat) : Int) = target
    · have hbeq : (getEntry a (((lo + hi) / 2 : Nat) : Int) == target) = true := beq_iff_eq.mpr heq
      simp only [hbeq, ↓reduceIte]
      intro _
      exact ⟨by omega, heq⟩
    · have hbeq : (getEntry a (((lo + hi) / 2 : Nat) : Int) == target) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      by_cases hltv : getEntry a (((lo + hi) / 2 : Nat) : Int) < target
      · simp only [if_pos hltv]
        exact bsearchLoop_sound a target ((lo + hi) / 2 + 1) hi hhi
      · simp only [if_neg hltv]
        exact bsearchLoop_sound a target lo ((lo + hi) / 2) (by omega)
  · simp only [dif_neg hlt]
    intro hge
    omega
termination_by hi - lo
decreasing_by
  all_goals omega

theorem bsearchLoop_complete (a : Array Int) (target : Int)
    (hsorted : ∀ i j : Int, (i ≥ 0 ∧ i ≤ j ∧ j < (a.size : Int)) → getEntry a i ≤ getEntry a j)
    (lo hi : Nat) (hhi : hi ≤ a.size)
    (idx : Int) (hlo : (lo : Int) ≤ idx) (hidx_hi : idx < (hi : Int))
    (hval : getEntry a idx = target) :
    bsearchLoop a target lo hi ≥ 0 := by
  have hlt : lo < hi := by omega
  rw [bsearchLoop]
  simp only [dif_pos hlt]
  have hmid_lt : (lo + hi) / 2 < hi := by omega
  have hmid_ge : lo ≤ (lo + hi) / 2 := by omega
  by_cases heq : getEntry a (((lo + hi) / 2 : Nat) : Int) = target
  · have hbeq : (getEntry a (((lo + hi) / 2 : Nat) : Int) == target) = true := beq_iff_eq.mpr heq
    simp only [hbeq, ↓reduceIte]
    omega
  · have hbeq : (getEntry a (((lo + hi) / 2 : Nat) : Int) == target) = false := beq_false_of_ne heq
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    by_cases hltv : getEntry a (((lo + hi) / 2 : Nat) : Int) < target
    · simp only [if_pos hltv]
      have hgt : (((lo + hi) / 2 + 1 : Nat) : Int) ≤ idx := by
        by_cases hc : idx ≤ (((lo + hi) / 2 : Nat) : Int)
        · have hmono := hsorted idx (((lo + hi) / 2 : Nat) : Int) ⟨by omega, hc, by omega⟩
          omega
        · omega
      exact bsearchLoop_complete a target hsorted ((lo + hi) / 2 + 1) hi hhi idx hgt hidx_hi hval
    · simp only [if_neg hltv]
      have hlt_idx : idx < (((lo + hi) / 2 : Nat) : Int) := by
        by_cases hc : (((lo + hi) / 2 : Nat) : Int) ≤ idx
        · have hmono := hsorted (((lo + hi) / 2 : Nat) : Int) idx ⟨by omega, hc, by omega⟩
          omega
        · omega
      exact bsearchLoop_complete a target hsorted lo ((lo + hi) / 2) (by omega) idx hlo hlt_idx hval
termination_by hi - lo
decreasing_by
  all_goals omega

def impl : Impl := {
  Array := Array Int
  length_of := fun a => (a.size : Int)
  entry_of := getEntry
  search := bsearch
}

theorem proof : Laws impl := {
  found_valid := by
    intro a t h
    rcases h with ⟨_, hge⟩
    exact bsearchLoop_sound a t 0 a.size (Nat.le_refl _) hge
  complete := by
    intro a t i h
    rcases h with ⟨hsorted, hi0, hilt, hval⟩
    exact bsearchLoop_complete a t hsorted 0 a.size (Nat.le_refl _) i (by omega) hilt hval
}
