import OMAStatements.S_mo_209493
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_209493.main := by
  intro S T
  have hS2 : S ^ 2 = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [S, Matrix.det_fin_two]
  · simp [T, Matrix.det_fin_two]
  · rw [hS2]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, T, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hS2]; simp
  · intro M; rw [hS2]; simp
