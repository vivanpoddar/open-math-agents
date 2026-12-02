import OMAStatements.S_oeis_a049828
import Mathlib

open OMA.S_oeis_a049828 in
theorem OMA.solution : type_of% @OMA.S_oeis_a049828.main := by
  intro n
  rcases n with _ | n
  · simp [eucl, euclAux]
  · unfold eucl
    rw [euclAux]
    simp only [Nat.add_one_ne_zero, if_false, Nat.mod_self, zero_add]
    rcases n with _ | n <;> simp [euclAux]
