import OMAStatements.S_mo_243756
import Mathlib

open OMA.S_mo_243756 in
theorem OMA.solution : type_of% @OMA.S_mo_243756.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  · intro x y hxy
    have hpos : 0 < x ^ 2 + y ^ 2 := by
      rcases hxy with h | h
      · have := pow_pos (abs_pos.mpr h) 2
        rw [sq_abs] at this
        nlinarith [sq_nonneg y]
      · have := pow_pos (abs_pos.mpr h) 2
        rw [sq_abs] at this
        nlinarith [sq_nonneg x]
    simp [A, B, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    constructor
    · nlinarith [sq_nonneg x, sq_nonneg y]
    · nlinarith [sq_nonneg (x - 9 / 10 * y), sq_nonneg x, sq_nonneg y]
  · simp [A, B, dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
