import OMAStatements.S_oeis_a356799
import Mathlib

open OMA.S_oeis_a356799

theorem OMA.solution : type_of% @OMA.S_oeis_a356799.main := by
  intro i hi
  interval_cases i <;> decide
