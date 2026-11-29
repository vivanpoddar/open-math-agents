import OMAStatements.S_oeis_a378419
import Mathlib

open OMA.S_oeis_a378419

theorem OMA.solution : type_of% @OMA.S_oeis_a378419.main := by
  intro n hn
  unfold a
  rw [if_neg]
  rw [Finset.mem_Icc]
  omega
