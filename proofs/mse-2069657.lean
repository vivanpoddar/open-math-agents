import OMAStatements.S_mse_2069657
import Mathlib

open OMA.S_mse_2069657 in
theorem OMA.solution : type_of% @OMA.S_mse_2069657.main := by
  constructor
  · intro a j ha h
    have h' : j * (a * (1 - a)) = 432 := by
      rw [div_eq_div_iff ha (by norm_num)] at h
      linarith
    have hj0 : j ≠ 0 := by
      intro hj; rw [hj] at h'; simp at h'
    rw [eq_div_iff hj0]
    linear_combination (-4) * h'
  · intro k hk
    have hpos : 0 ≤ 4 * k ^ 2 - 1728 ^ 2 := by nlinarith
    have hs : Real.sqrt (4 * k ^ 2 - 1728 ^ 2) ^ 2 = 4 * k ^ 2 - 1728 ^ 2 := Real.sq_sqrt hpos
    have hs0 : 0 ≤ Real.sqrt (4 * k ^ 2 - 1728 ^ 2) := Real.sqrt_nonneg _
    have hslt : Real.sqrt (4 * k ^ 2 - 1728 ^ 2) < -2 * k := by nlinarith
    have hd : 0 < d k := by
      unfold d
      have : 2 * k + Real.sqrt (4 * k ^ 2 - 1728 ^ 2) < 0 := by linarith
      have : 0 < -(2 * k + Real.sqrt (4 * k ^ 2 - 1728 ^ 2)) := by linarith
      positivity
    have hq : (d k) ^ 2 + (k / 432) * d k + 1 = 0 := by
      unfold d
      linear_combination (1 / 1728 ^ 2 : ℝ) * hs
    refine ⟨hd, hq, ?_⟩
    have hd0 : d k ≠ 0 := hd.ne'
    have h1 : d k * (d k + (d k)⁻¹) = d k * (-k / 432) := by
      rw [mul_add, mul_inv_cancel₀ hd0]
      linear_combination hq
    exact mul_left_cancel₀ hd0 h1
