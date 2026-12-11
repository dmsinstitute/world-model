import Spec

open FelSpec

structure MyEscrow where
  deposit : Int
  released : Int
  deadline : Int
  approved : Bool
  disputed : Bool
  settled : Bool
  deriving Repr, DecidableEq

def releaseFunds (e : MyEscrow) (t m : Int) : MyEscrow :=
  if e.approved = true ∧ e.disputed = false ∧ e.settled = false ∧ t ≤ e.deadline ∧ 0 ≤ m ∧ e.released + m ≤ e.deposit then
    { e with
      released := e.released + m
      settled := e.released + m == e.deposit }
  else
    e

def impl : Impl := {
  Escrow := MyEscrow
  deposit_of := fun e => e.deposit
  released_of := fun e => e.released
  deadline_of := fun e => e.deadline
  approved := fun e => e.approved = true
  disputed := fun e => e.disputed = true
  settled := fun e => e.settled = true
  release := releaseFunds
}

theorem proof : Laws impl := {
  expired_blocks_release := by
    intro (e : MyEscrow) t m hgt
    dsimp [impl, releaseFunds] at hgt ⊢
    split
    · rename_i h; rcases h with ⟨_, _, _, hle, _, _⟩; omega
    · rfl
  valid_release_pays := by
    intro (e : MyEscrow) t m h
    rcases h with ⟨hrel, hm, hcap⟩
    rcases hrel with ⟨happ, hndisp, hnset, hle⟩
    dsimp [impl, releaseFunds] at happ hndisp hnset hle hm hcap ⊢
    split
    · rfl
    · rename_i hnot
      exfalso
      apply hnot
      have hdisp_f : e.disputed = false := by cases hc : e.disputed <;> simp_all
      have hset_f : e.settled = false := by cases hc : e.settled <;> simp_all
      exact ⟨happ, hdisp_f, hset_f, hle, by omega, hcap⟩
  never_exceeds_deposit := by
    intro (e : MyEscrow) t m h
    rcases h with ⟨⟨h0, hle⟩, hm⟩
    dsimp [impl, releaseFunds] at h0 hle hm ⊢
    split
    · rename_i hok
      rcases hok with ⟨_, _, _, _, _, hcap⟩
      dsimp
      exact ⟨by omega, hcap⟩
    · exact ⟨h0, hle⟩
  no_double_release := by
    intro (e : MyEscrow) t m hset
    dsimp [impl, releaseFunds] at hset ⊢
    split
    · rename_i h; rcases h with ⟨_, _, hsf, _, _, _⟩; rw [hset] at hsf; exact Bool.noConfusion hsf
    · rfl
  dispute_blocks_release := by
    intro (e : MyEscrow) t m hdisp
    dsimp [impl, releaseFunds] at hdisp ⊢
    split
    · rename_i h; rcases h with ⟨_, hdf, _, _, _, _⟩; rw [hdisp] at hdf; exact Bool.noConfusion hdf
    · rfl
}
