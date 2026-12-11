import Spec

open FelSpec

def getAt (xs : List Int) (i : Int) : Int :=
  if h : 0 ≤ i ∧ i.toNat < xs.length then xs[i.toNat] else 0

-- O(|A| + |B|) two-pointer merge of two sorted lists.
def mergeLists : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x ≤ y then x :: mergeLists xs (y :: ys)
    else y :: mergeLists (x :: xs) ys

theorem mergeLists_length (xs ys : List Int) :
    (mergeLists xs ys).length = xs.length + ys.length := by
  match xs, ys with
  | [], ys => simp [mergeLists]
  | x :: xs, [] => simp [mergeLists]
  | x :: xs, y :: ys =>
    simp only [mergeLists]
    split
    · simp [mergeLists_length xs (y :: ys)]; omega
    · simp [mergeLists_length (x :: xs) ys]; omega

theorem mem_mergeLists (xs ys : List Int) (v : Int) :
    v ∈ mergeLists xs ys ↔ v ∈ xs ∨ v ∈ ys := by
  match xs, ys with
  | [], ys => simp [mergeLists]
  | x :: xs, [] => simp [mergeLists]
  | x :: xs, y :: ys =>
    simp only [mergeLists]
    split
    · simp only [List.mem_cons, mem_mergeLists xs (y :: ys)]
      constructor
      · intro h
        rcases h with rfl | h | h
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · intro h
        rcases h with (rfl | h) | h
        · exact Or.inl rfl
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    · simp only [List.mem_cons, mem_mergeLists (x :: xs) ys]
      constructor
      · intro h
        rcases h with rfl | h | h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · intro h
        rcases h with h | (rfl | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)

def isSortedList : List Int → Prop
  | [] => True
  | x :: xs => (∀ z, z ∈ xs → x ≤ z) ∧ isSortedList xs

theorem mergeLists_sorted (xs ys : List Int) (hx : isSortedList xs) (hy : isSortedList ys) :
    isSortedList (mergeLists xs ys) := by
  match xs, ys with
  | [], ys => simpa [mergeLists] using hy
  | x :: xs, [] => simpa [mergeLists] using hx
  | x :: xs, y :: ys =>
    rcases hx with ⟨hx_hd, hx_tl⟩
    rcases hy with ⟨hy_hd, hy_tl⟩
    simp only [mergeLists]
    split
    · rename_i hxy
      refine ⟨?_, mergeLists_sorted xs (y :: ys) hx_tl ⟨hy_hd, hy_tl⟩⟩
      intro z hz
      rw [mem_mergeLists] at hz
      rcases hz with hzx | hzy
      · exact hx_hd z hzx
      · rcases List.mem_cons.mp hzy with rfl | hzy'
        · exact hxy
        · have hyz := hy_hd z hzy'
          omega
    · rename_i hnot
      refine ⟨?_, mergeLists_sorted (x :: xs) ys ⟨hx_hd, hx_tl⟩ hy_tl⟩
      intro z hz
      rw [mem_mergeLists] at hz
      rcases hz with hzx | hzy
      · rcases List.mem_cons.mp hzx with rfl | hzx'
        · omega
        · have hxz := hx_hd z hzx'
          omega
      · exact hy_hd z hzy

theorem isSortedList_get (xs : List Int) (hs : isSortedList xs)
    (i j : Nat) (hij : i ≤ j) (hj : j < xs.length) :
    xs[i] ≤ xs[j] := by
  induction xs generalizing i j with
  | nil => simp at hj
  | cons x tl ih =>
    rcases hs with ⟨h_hd, h_tl⟩
    cases i with
    | zero =>
      cases j with
      | zero => exact Int.le_refl _
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        have hj' : j' < tl.length := by simp at hj; omega
        exact h_hd tl[j'] (List.getElem_mem _)
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ]
        exact ih h_tl i' j' (by omega) (by simp at hj; omega)

theorem get_to_isSortedList (xs : List Int)
    (h : ∀ (i j : Nat) (hij : i ≤ j) (hj : j < xs.length), xs[i]'(by omega) ≤ xs[j]'hj) :
    isSortedList xs := by
  induction xs with
  | nil => trivial
  | cons x tl ih =>
    constructor
    · intro z hz
      rcases List.getElem_of_mem hz with ⟨k, hk, rfl⟩
      have h0 := h 0 (k + 1) (Nat.zero_le _) (by simp; omega)
      simpa using h0
    · apply ih
      intro i j hij hj
      have h' := h (i + 1) (j + 1) (by omega) (by simp; omega)
      simpa using h'

def impl : Impl := {
  Array := List Int
  length_of := fun xs => (xs.length : Int)
  entry_of := getAt
  merge := mergeLists
}

theorem sorted_to_list (xs : List Int) (h : sorted impl xs) : isSortedList xs := by
  apply get_to_isSortedList
  intro i j hij hj
  have hspec := h (i : Int) (j : Int) ⟨by omega, by omega, by dsimp [impl]; omega⟩
  dsimp [impl, getAt] at hspec
  split at hspec
  · split at hspec
    · exact hspec
    · rename_i hneg; exfalso; apply hneg; exact ⟨by omega, by omega⟩
  · rename_i hneg; exfalso; apply hneg; exact ⟨by omega, by omega⟩

theorem list_to_sorted (xs : List Int) (h : isSortedList xs) : sorted impl xs := by
  intro i j hb
  rcases hb with ⟨hi0, hij, hjlt⟩
  dsimp [impl, getAt] at hjlt ⊢
  split
  · split
    · exact isSortedList_get xs h i.toNat j.toNat (by omega) (by omega)
    · rename_i hneg; exfalso; apply hneg; exact ⟨by omega, by omega⟩
  · rename_i hneg; exfalso; apply hneg; exact ⟨by omega, by omega⟩

theorem contains_iff_mem (xs : List Int) (v : Int) :
    contains impl xs v ↔ v ∈ xs := by
  constructor
  · intro hc
    rcases hc with ⟨k, hk0, hklt, hval⟩
    dsimp [impl, getAt] at hklt hval
    split at hval
    · rw [← hval]
      exact List.getElem_mem _
    · rename_i hneg; exfalso; apply hneg; exact ⟨by omega, by omega⟩
  · intro hmem
    rcases List.getElem_of_mem hmem with ⟨k, hk, rfl⟩
    refine ⟨(k : Int), by omega, by dsimp [impl]; omega, ?_⟩
    dsimp [impl, getAt]
    split
    · rfl
    · rename_i hneg; exfalso; apply hneg; exact ⟨by omega, by omega⟩

theorem proof : Laws impl := {
  merge_length := by
    intro (a : List Int) (b : List Int)
    dsimp [impl]
    rw [mergeLists_length]
    omega
  merge_sorted := by
    intro (a : List Int) (b : List Int) h
    rcases h with ⟨ha, hb⟩
    exact list_to_sorted (mergeLists a b) (mergeLists_sorted a b (sorted_to_list a ha) (sorted_to_list b hb))
  merge_preserves_left := by
    intro (a : List Int) (b : List Int) v h
    rcases h with ⟨_, _, hca⟩
    change contains impl (mergeLists a b) v
    rw [contains_iff_mem] at hca ⊢
    exact (mem_mergeLists a b v).mpr (Or.inl hca)
  merge_preserves_right := by
    intro (a : List Int) (b : List Int) v h
    rcases h with ⟨_, _, hcb⟩
    change contains impl (mergeLists a b) v
    rw [contains_iff_mem] at hcb ⊢
    exact (mem_mergeLists a b v).mpr (Or.inr hcb)
  merge_no_hallucination := by
    intro (a : List Int) (b : List Int) v h
    rcases h with ⟨_, _, hcm⟩
    change contains impl (mergeLists a b) v at hcm
    rw [contains_iff_mem] at hcm
    rw [contains_iff_mem, contains_iff_mem]
    exact (mem_mergeLists a b v).mp hcm
}
