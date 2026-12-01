import OMAStatements.S_mo_513971
import Mathlib

open OMA.S_mo_513971

theorem OMA.solution : type_of% @OMA.S_mo_513971.main := by
  constructor
  · decide +kernel
  · refine ⟨![![false, true, false], ![true, false, true], ![true, true, false]], ?_⟩
    intro t h1 h2
    have h3 : t < 3 := by omega
    interval_cases t <;> decide +kernel
