import OMAStatements.S_mo_485162
import Mathlib

open OMA.S_mo_485162 in
theorem OMA.solution : type_of% @OMA.S_mo_485162.main := by
  have hB : ∀ m : ℕ, B m = (Nat.centralBinom m : ℚ) := by
    intro m
    simp [B, Nat.centralBinom_eq_two_mul_choose]
  have step : ∀ m : ℕ, B (m + 1) = 2 * (2 * (m : ℚ) + 1) * B m / ((m : ℚ) + 1) := by
    intro m
    rw [hB, hB, eq_div_iff (by positivity)]
    have h0 := Nat.succ_mul_centralBinom_succ m
    have h' : ((m + 1 : ℕ) : ℚ) * (Nat.centralBinom (m + 1) : ℚ)
        = ((2 * (2 * m + 1) : ℕ) : ℚ) * (Nat.centralBinom m : ℚ) := by
      exact_mod_cast h0
    push_cast at h'
    linear_combination h'
  constructor
  · intro n
    rw [step n, step (2 * n)]
    push_cast
    field_simp
    ring
  · intro n k
    rw [step n, step (n + k)]
    push_cast
    field_simp
    ring
