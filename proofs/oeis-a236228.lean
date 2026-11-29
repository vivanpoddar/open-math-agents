import OMAStatements.S_oeis_a236228
import Mathlib

open OMA.S_oeis_a236228

theorem OMA.solution : type_of% @OMA.S_oeis_a236228.main := by
  refine ⟨Nat.count Nat.Prime 65537 + 1, ?_, 30, le_refl _, 1, 32769, ?_⟩
  · have h1 : Nat.count Nat.Prime 3 ≤ Nat.count Nat.Prime 65537 :=
      Nat.count_monotone _ (by norm_num)
    have h2 : Nat.count Nat.Prime 3 = 1 := by decide
    omega
  · show 2 ^ 30 + (prime (Nat.count Nat.Prime 65537 + 1)) ^ 1 = 32769 ^ 2
    unfold prime
    rw [Nat.add_sub_cancel, Nat.nth_count (by norm_num : Nat.Prime 65537)]
    norm_num
