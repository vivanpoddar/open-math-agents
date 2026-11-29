import OMAStatements.S_oeis_a008780
import Mathlib

open OMA.S_oeis_a008780

theorem OMA.solution : type_of% @OMA.S_oeis_a008780.main := by
  intro n
  unfold a p
  have h5 := Nat.choose_le_choose 5 (Nat.le_add_right n 1)
  have h4 := Nat.choose_le_choose 4 (Nat.le_add_right n 1)
  have h3 := Nat.choose_le_choose 3 (Nat.le_add_right n 1)
  have h2 := Nat.choose_le_choose 2 (Nat.le_add_right n 1)
  omega
