import OMAStatements.S_oeis_a400812
import Mathlib

open OMA.S_oeis_a400812

theorem OMA.solution : type_of% @OMA.S_oeis_a400812.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  rw [show m + 5 - 1 = m + 4 from by omega, show m + 5 - 2 = m + 3 from by omega,
    show m + 5 - 3 = m + 2 from by omega, show m + 5 - 4 = m + 1 from by omega,
    show m + 5 - 5 = m from by omega]
  rfl
