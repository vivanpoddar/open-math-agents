import OMAStatements.S_mse_3385196
import Mathlib

open OMA.S_mse_3385196 in
theorem OMA.solution : type_of% @OMA.S_mse_3385196.main := by
  intro S hS k h
  have hSq : (0 : ℚ) < S := by exact_mod_cast hS
  have hsim : similarity 1 (2 * S) = (1 + 2 * S) / (4 * S) := by
    unfold similarity
    rw [Nat.gcd_one_left]
    push_cast
    field_simp
    ring
  rw [hsim, div_div_eq_mul_div, div_eq_iff (by positivity)] at h
  have h' : S * (4 * S) = k * (1 + 2 * S) := by exact_mod_cast h
  rcases le_or_gt k (2 * S - 1) with hk | hk
  · have : k * (1 + 2 * S) ≤ (2 * S - 1) * (1 + 2 * S) := Nat.mul_le_mul_right _ hk
    obtain ⟨T, rfl⟩ : ∃ T, S = T + 1 := ⟨S - 1, by omega⟩
    rw [show 2 * (T + 1) - 1 = 2 * T + 1 by omega] at this
    nlinarith
  · have : 2 * S * (1 + 2 * S) ≤ k * (1 + 2 * S) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
