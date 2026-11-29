import OMAStatements.S_oeis_a278992
import Mathlib

open OMA.S_oeis_a278992

theorem OMA.solution : type_of% @OMA.S_oeis_a278992.main := by
  intro n h1 h2
  interval_cases n <;> decide
