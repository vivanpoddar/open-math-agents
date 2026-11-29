import OMAStatements.S_oeis_a304321
import Mathlib

open OMA.S_oeis_a304321

theorem OMA.solution : type_of% @OMA.S_oeis_a304321.main := by
  intro n
  rcases Nat.lt_or_ge n 40 with h | h
  · interval_cases n <;> decide
  · have hl : rowTable.length = 39 := by decide
    unfold a
    rw [List.getD_eq_default _ _ (by rw [hl]; omega)]
    norm_num
