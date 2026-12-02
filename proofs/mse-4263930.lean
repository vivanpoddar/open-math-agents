import OMAStatements.S_mse_4263930
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4263930.main := by
  intro m t r ht hm
  have hA : (1 : ℤ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
  generalize (2 : ℤ) ^ r = A at *
  rcases le_total A t with h | h
  · rw [min_eq_left h, max_eq_right h] at hm
    rw [min_eq_left h, abs_of_nonpos (by linarith : A - t ≤ 0)]
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ m + A) (by linarith : (0 : ℤ) ≤ t - 1 - m)]
  · rw [min_eq_right h, max_eq_left h] at hm
    rw [min_eq_right h, abs_of_nonneg (by linarith : 0 ≤ A - t)]
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ m + t) (by linarith : (0 : ℤ) ≤ A - 1 - m)]
