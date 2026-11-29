import OMAStatements.S_oeis_a336090
import Mathlib

open OMA.S_oeis_a336090

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a336090.main) := by
  intro h
  have h15 := h 15 (le_refl 15)
  have z : a 15 = 0 := by decide
  omega
