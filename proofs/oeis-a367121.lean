import OMAStatements.S_oeis_a367121
import Mathlib

open OMA.S_oeis_a367121

theorem OMA.solution : type_of% @OMA.S_oeis_a367121.main := by
  intro n
  have e : 17 * n ^ 4 + 38 * n ^ 3 + 43 * n ^ 2 + 28 * n + 8
      = 2 * (8 * n ^ 4 + 19 * n ^ 3 + 21 * n ^ 2 + 14 * n + 4) + n ^ 2 * (n ^ 2 + 1) := by ring
  have h : 2 ∣ 17 * n ^ 4 + 38 * n ^ 3 + 43 * n ^ 2 + 28 * n + 8 := by
    rw [e]
    exact dvd_add (dvd_mul_right _ _) (Nat.even_mul_succ_self (n ^ 2)).two_dvd
  unfold a
  rw [Nat.cast_div h (by norm_num)]
  push_cast
  ring
