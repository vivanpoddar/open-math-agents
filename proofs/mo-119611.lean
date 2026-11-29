import OMAStatements.S_mo_119611
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_119611.main := by
  intro n h0 h1
  simp only [ArithmeticFunction.sigma_apply]
  revert h0
  revert n
  decide +kernel
