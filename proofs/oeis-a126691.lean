import OMAStatements.S_oeis_a126691
import Mathlib

open OMA.S_oeis_a126691

theorem OMA.solution : type_of% @OMA.S_oeis_a126691.main := by
  intro p
  unfold IsTerm
  by_cases hp : p ≤ 100
  · interval_cases p <;> decide
  · constructor
    · rintro ⟨_, h2⟩
      have : 100 - p = 0 := by omega
      rw [this] at h2
      exact absurd h2 (by decide)
    · intro h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      omega
