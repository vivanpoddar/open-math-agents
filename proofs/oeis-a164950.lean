import OMAStatements.S_oeis_a164950
import Mathlib

open OMA.S_oeis_a164950

theorem OMA.solution : type_of% @OMA.S_oeis_a164950.main := by
  intro n hn
  unfold a
  rw [if_neg (by omega)]
  split_ifs with h
  · simp [h]
  · simp [h]
