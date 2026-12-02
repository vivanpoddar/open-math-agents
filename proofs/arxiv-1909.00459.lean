import OMAStatements.S_arxiv_1909_00459
import Mathlib

-- Disproof: p = 10, x = y = e gives f(2e) = (1 + (1 + log 2)^10) 2e > 380 e,
-- while the right side is 2 (1 + (log 2)^10) 4e < 16 e.

open OMA.S_arxiv_1909_00459 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1909_00459.main) := by
  intro h
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have key := h 10 (by norm_num) (Real.exp 1) (Real.exp 1) he.le he.le
  have hp1 : Real.posLog (Real.exp 1) = 1 := by
    rw [Real.posLog, Real.log_exp]; norm_num
  have hp2 : Real.posLog (Real.exp 1 + Real.exp 1) = Real.log 2 + 1 := by
    rw [← two_mul, Real.posLog, Real.log_mul (by norm_num) he.ne', Real.log_exp]
    rw [max_eq_right (by linarith)]
  unfold f at key
  rw [hp1, hp2] at key
  have h10 : (10 : ℝ) = ((10 : ℕ) : ℝ) := by norm_num
  rw [h10, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast] at key
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have hA : (190 : ℝ) ≤ (Real.log 2 + 1) ^ 10 := by
    calc (190 : ℝ) ≤ (1.69 : ℝ) ^ 10 := by norm_num
      _ ≤ (Real.log 2 + 1) ^ 10 := by
        apply pow_le_pow_left₀ (by norm_num); linarith
  have hB : Real.log 2 ^ 10 ≤ 1 := pow_le_one₀ hl2.le (by linarith)
  norm_num at key
  nlinarith [mul_le_mul_of_nonneg_right hA he.le, mul_le_mul_of_nonneg_right hB he.le]
