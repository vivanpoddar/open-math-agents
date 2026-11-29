import OMAStatements.S_oeis_a394511
import Mathlib

open OMA.S_oeis_a394511

theorem OMA.solution : type_of% @OMA.S_oeis_a394511.main := by
  intro n hn
  unfold a
  rw [if_neg (by omega), if_neg (by omega)]
  omega
