import OMAStatements.S_mse_2066932
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2066932.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s u v
    have hs : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs0 : 0 < s := Real.sqrt_pos.mpr (by norm_num)
    have hu : u = 2241 - 1584 * s := by
      show 9 * (1 - 2 * s) ^ 2 / (1 + s) ^ 4 = _
      rw [div_eq_iff (by positivity)]
      linear_combination (1116 + 3708 * s + 4095 * s ^ 2 + 1584 * s ^ 3) * hs
    have hv : v = 3 / 8 * (2 + s) := by
      show 3 / (4 * s) * (1 + s) = _
      rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
      linear_combination (-(3 / 2 : ℝ)) * hs
    rw [hu, hv]
    constructor
    · linear_combination (1584 : ℝ) ^ 2 * hs
    · linear_combination (9 / 2 : ℝ) * hs
  · have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    rw [div_pow, mul_pow, h]; norm_num
  · have h := Real.sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num)
    rw [div_pow, mul_pow, h]; norm_num
  · have h1 : Real.sqrt (Real.sqrt 11) ^ 4 = 11 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt (by norm_num)]
    rw [div_pow, mul_pow, h1]; norm_num
