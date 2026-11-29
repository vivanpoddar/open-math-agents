import OMAStatements.S_mo_139299
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_139299.main := by
  refine ⟨Real.sqrt (1 / 2), ?_, ?_⟩
  · rw [Real.sq_sqrt (by norm_num)]; norm_num
  · intro x y h
    have ht : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 := Real.mul_self_sqrt (by norm_num)
    have ht2 : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    rw [ht, ht2]
    nlinarith [sq_nonneg (x - y)]
