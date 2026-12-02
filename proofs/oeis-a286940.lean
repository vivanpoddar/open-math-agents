import OMAStatements.S_oeis_a286940
import Mathlib

open OMA.S_oeis_a286940 in
theorem OMA.solution : type_of% @OMA.S_oeis_a286940.main := by
  intro n h1 h2
  interval_cases n <;> decide +kernel
