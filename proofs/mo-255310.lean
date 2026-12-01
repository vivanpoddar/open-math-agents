import OMAStatements.S_mo_255310
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_255310.main := by
  ext n
  rcases n with _ | _ | n
  · simp [OMA.S_mo_255310.fibSeries, sub_mul, pow_two, mul_assoc]
  · simp [OMA.S_mo_255310.fibSeries, sub_mul, pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul]
  · simp [OMA.S_mo_255310.fibSeries, sub_mul, pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul,
      Nat.fib_add_two, PowerSeries.coeff_X]
