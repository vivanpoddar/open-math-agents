import OMAStatements.S_oeis_a144437
import Mathlib

open OMA.S_oeis_a144437

theorem OMA.solution : type_of% @OMA.S_oeis_a144437.main := by
  intro n _
  unfold a
  rw [Nat.add_mod_right]
