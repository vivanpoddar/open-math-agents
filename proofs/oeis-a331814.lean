import OMAStatements.S_oeis_a331814
import Mathlib

open OMA.S_oeis_a331814

theorem OMA.solution : type_of% @OMA.S_oeis_a331814.main := by
  intro n hn
  rcases Nat.lt_or_ge n 27 with h | h
  · interval_cases n <;> decide
  · have z : a n = 0 := by
      unfold a
      rw [List.getD_eq_default _ _ (by simp; omega)]
    rw [z]
    simp
