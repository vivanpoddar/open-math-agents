import OMAStatements.S_mo_116687
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_116687.main := by
  intro p _ a b
  split_ifs with h
  · subst h
    rw [Finset.card_eq_one]
    refine ⟨a, ?_⟩
    ext x
    simp [sub_eq_zero, eq_comm]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro x - ⟨h1, h2⟩
    rw [sub_eq_zero] at h1 h2
    exact h (h1.trans h2.symm)
