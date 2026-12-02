import OMAStatements.S_mse_4265002
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4265002.main := by
  intro n q s t i k hi h1 h2 h3
  constructor
  · linear_combination (-(q - 1)) * h1 + i * h3 + q * h2
  · rw [eq_div_iff (mul_ne_zero two_ne_zero hi)]
    linear_combination (-i) * h1 + (-2) * h2
