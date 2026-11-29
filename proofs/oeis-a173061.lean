import OMAStatements.S_oeis_a173061
import Mathlib

open OMA.S_oeis_a173061

theorem OMA.solution : type_of% @OMA.S_oeis_a173061.main := by
  intro n hn
  interval_cases n <;> decide
