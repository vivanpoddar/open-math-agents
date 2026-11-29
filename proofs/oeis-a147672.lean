import OMAStatements.S_oeis_a147672
import Mathlib

open OMA.S_oeis_a147672

theorem OMA.solution : type_of% @OMA.S_oeis_a147672.main := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [show m + 4 - 2 = m + 2 from by omega, show m + 4 - 1 = m + 3 from by omega]
  rfl
