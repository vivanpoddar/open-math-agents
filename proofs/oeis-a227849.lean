import OMAStatements.S_oeis_a227849
import Mathlib

open OMA.S_oeis_a227849 in
theorem OMA.solution : type_of% @OMA.S_oeis_a227849.main := by
  intro n
  unfold a
  split_ifs with h
  · generalize (3 * n ^ 2) / 14 = m
    omega
  · generalize (3 * n ^ 2 + 7) / 14 = m
    omega
