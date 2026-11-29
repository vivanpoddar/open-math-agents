import OMAStatements.S_mo_131931
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_131931.main := by
  have e : ((540 : ℝ) ^ 2 + 360 ^ 2) = 421200 := by norm_num
  rw [e]
  have hL : (648.99922958 : ℝ) < Real.sqrt 421200 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hU : Real.sqrt 421200 < (648.99922959 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨by norm_num, by linarith, ?_, ?_, ?_⟩
  · norm_num; linarith
  · rw [abs_lt]; constructor <;> norm_num <;> linarith
  · rw [abs_lt]; constructor <;> norm_num <;> linarith
