import OMAStatements.S_oeis_a241017
import Mathlib

open OMA.S_oeis_a241017

theorem OMA.solution : type_of% @OMA.S_oeis_a241017.main := by
  unfold sierpinskiS proposedDelta
  have hG : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hpi : 0 < Real.pi := Real.pi_pos
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow, Real.log_pow, h4]
  push_cast
  ring
