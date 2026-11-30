import OMAStatements.S_mo_38499
import Mathlib

open CategoryTheory TopCat

theorem OMA.solution : type_of% @OMA.S_mo_38499.main := by
  intro X F G φ hφ x
  have := TopCat.Presheaf.stalk_mono_of_mono φ x
  exact (CategoryTheory.mono_iff_injective _).1 this
