import OMAStatements.S_oeis_a279241
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a279241.main := by
  intro n m h
  rw [← h]
  ring
