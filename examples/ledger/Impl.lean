import Spec

open FelSpec

-- Association-list finite map from AccountId (Nat) to Balance (Int),
-- with total_of genuinely computed by summing all balances (not cached!).
def lookupBal (xs : List (Nat × Int)) (k : Nat) : Int :=
  match xs with
  | [] => 0
  | (a, v) :: rest => if a = k then v else lookupBal rest k

def addDelta (xs : List (Nat × Int)) (k : Nat) (d : Int) : List (Nat × Int) :=
  match xs with
  | [] => [(k, d)]
  | (a, v) :: rest => if a = k then (a, v + d) :: rest else (a, v) :: addDelta rest k d

def sumBalances (xs : List (Nat × Int)) : Int :=
  match xs with
  | [] => 0
  | (_, v) :: rest => v + sumBalances rest

theorem lookupBal_addDelta_same (xs : List (Nat × Int)) (k : Nat) (d : Int) :
    lookupBal (addDelta xs k d) k = lookupBal xs k + d := by
  induction xs with
  | nil =>
    simp [addDelta, lookupBal]
  | cons hd tl ih =>
    rcases hd with ⟨a, v⟩
    by_cases h : a = k
    · subst h
      simp [addDelta, lookupBal]
    · simp [addDelta, lookupBal, h, ih]

theorem lookupBal_addDelta_other (xs : List (Nat × Int)) (k q : Nat) (d : Int) (hne : k ≠ q) :
    lookupBal (addDelta xs k d) q = lookupBal xs q := by
  induction xs with
  | nil =>
    simp [addDelta, lookupBal, hne]
  | cons hd tl ih =>
    rcases hd with ⟨a, v⟩
    by_cases hak : a = k
    · subst hak
      simp [addDelta, lookupBal, hne]
    · by_cases haq : a = q
      · subst haq
        simp [addDelta, lookupBal, hak]
      · simp [addDelta, lookupBal, hak, haq, ih]

theorem sumBalances_addDelta (xs : List (Nat × Int)) (k : Nat) (d : Int) :
    sumBalances (addDelta xs k d) = sumBalances xs + d := by
  induction xs with
  | nil =>
    simp [addDelta, sumBalances]
  | cons hd tl ih =>
    rcases hd with ⟨a, v⟩
    by_cases h : a = k
    · subst h
      simp [addDelta, sumBalances]
      omega
    · simp [addDelta, sumBalances, h, ih]
      omega

structure MyLedger where
  entries : List (Nat × Int)
  isFrozen : Nat → Bool

def transferFunds (l : MyLedger) (s r : Nat) (m : Int) : MyLedger :=
  if s ≠ r ∧ l.isFrozen s = false ∧ 0 ≤ m ∧ m ≤ lookupBal l.entries s then
    { l with entries := addDelta (addDelta l.entries s (-m)) r m }
  else
    l

def impl : Impl := {
  Ledger := MyLedger
  Account := Nat
  balance_of := fun a l => lookupBal l.entries a
  total_of := fun l => sumBalances l.entries
  frozen := fun a l => l.isFrozen a = true
  transfer := transferFunds
}

theorem proof : Laws impl := {
  conservation_of_supply := by
    intro (l : MyLedger) (s : Nat) (r : Nat) m
    dsimp [impl, transferFunds]
    split
    · dsimp
      rw [sumBalances_addDelta, sumBalances_addDelta]
      omega
    · rfl

  preserves_solvency := by
    intro (l : MyLedger) (s : Nat) (r : Nat) m hsolv
    intro (k : Nat)
    dsimp [solvent, impl, transferFunds] at hsolv ⊢
    split
    · rename_i hok
      rcases hok with ⟨hne, _, hm0, hmle⟩
      dsimp
      by_cases hkr : k = r
      · subst hkr
        rw [lookupBal_addDelta_same, lookupBal_addDelta_other _ s k _ hne]
        have hk0 := hsolv k
        omega
      · rw [lookupBal_addDelta_other _ r k _ (Ne.symm hkr)]
        by_cases hks : k = s
        · subst hks
          rw [lookupBal_addDelta_same]
          omega
        · rw [lookupBal_addDelta_other _ s k _ (Ne.symm hks)]
          exact hsolv k
    · exact hsolv k

  frame_other_accounts := by
    intro (l : MyLedger) (s : Nat) (r : Nat) (k : Nat) m h
    rcases h with ⟨hks, hkr⟩
    dsimp [impl, transferFunds] at hks hkr ⊢
    split
    · dsimp
      rw [lookupBal_addDelta_other _ r k _ (Ne.symm hkr)]
      rw [lookupBal_addDelta_other _ s k _ (Ne.symm hks)]
    · rfl

  self_transfer_noop := by
    intro (l : MyLedger) (s : Nat) m
    dsimp [impl, transferFunds]
    split
    · rename_i hok
      rcases hok with ⟨hne, _⟩
      exact False.elim (hne rfl)
    · rfl

  valid_transfer_debits_and_credits := by
    intro (l : MyLedger) (s : Nat) (r : Nat) m h
    rcases h with ⟨hne, hnf, hm0, hmle⟩
    dsimp [impl, transferFunds] at hne hnf hm0 hmle ⊢
    have hf : l.isFrozen s = false := by cases hc : l.isFrozen s <;> simp_all
    have hok : s ≠ r ∧ l.isFrozen s = false ∧ 0 ≤ m ∧ m ≤ lookupBal l.entries s :=
      ⟨hne, hf, by omega, hmle⟩
    rw [if_pos hok]
    dsimp
    constructor
    · rw [lookupBal_addDelta_other _ r s _ (Ne.symm hne), lookupBal_addDelta_same]
      omega
    · rw [lookupBal_addDelta_same, lookupBal_addDelta_other _ s r _ hne]

  frozen_sender_blocked := by
    intro (l : MyLedger) (s : Nat) (r : Nat) m hf
    dsimp [impl, transferFunds] at hf ⊢
    have hnot : ¬(s ≠ r ∧ l.isFrozen s = false ∧ 0 ≤ m ∧ m ≤ lookupBal l.entries s) := by
      intro h; rcases h with ⟨_, hfalse, _, _⟩; rw [hf] at hfalse; exact Bool.noConfusion hfalse
    rw [if_neg hnot]
    exact ⟨rfl, rfl⟩

  overdraft_blocked := by
    intro (l : MyLedger) (s : Nat) (r : Nat) m hov
    dsimp [impl, transferFunds] at hov ⊢
    have hnot : ¬(s ≠ r ∧ l.isFrozen s = false ∧ 0 ≤ m ∧ m ≤ lookupBal l.entries s) := by
      intro h; rcases h with ⟨_, _, _, hle⟩; omega
    rw [if_neg hnot]
    exact ⟨rfl, rfl⟩
}
