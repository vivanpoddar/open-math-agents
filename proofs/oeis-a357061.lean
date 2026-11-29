import OMAStatements.S_oeis_a357061
import Mathlib

open OMA.S_oeis_a357061

theorem OMA.solution : type_of% @OMA.S_oeis_a357061.main := by
  intro n hodd hn
  rcases Nat.lt_or_ge n 42 with h | h
  · interval_cases n <;> first | decide | exact absurd hodd (by decide)
  · unfold a
    rw [List.getD_eq_default _ _ (by simp; omega)]
    have hp : 0 < 8 * n ^ 2 + 4 := by positivity
    omega
