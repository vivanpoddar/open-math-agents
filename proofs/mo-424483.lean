import OMAStatements.S_mo_424483
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_424483.main := by
  simp only [OMA.S_mo_424483.f, ArithmeticFunction.moebius, ArithmeticFunction.coe_mk, ArithmeticFunction.cardFactors_apply]
  decide +kernel
