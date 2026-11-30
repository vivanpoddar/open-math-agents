import OMAStatements.S_oeis_a353717
import Mathlib

open OMA.S_oeis_a353717 in
theorem OMA.solution : type_of% @OMA.S_oeis_a353717.main := by
  classical
  intro a _ hbij
  have key : ∀ m, ∃ n, a n = m ∧ index a m = (n : ℤ) := by
    intro m
    have h : ∃ n, a n = m := hbij.2 m
    refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
    unfold index
    rw [dif_pos h]
  refine ⟨fun n => ?_, fun m => ?_⟩
  · obtain ⟨k, hk, hi⟩ := key (a n)
    rw [hi, hbij.1 hk]
  · obtain ⟨k, hk, hi⟩ := key m
    rw [hi, Int.toNat_natCast, hk]
