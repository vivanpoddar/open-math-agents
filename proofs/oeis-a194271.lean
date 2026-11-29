import OMAStatements.S_oeis_a194271
import Mathlib

open OMA.S_oeis_a194271

theorem OMA.solution : type_of% @OMA.S_oeis_a194271.main := by
  intro k hk h
  have hk6 : k < 6 := by
    by_contra hc
    push_neg at hc
    have h2 : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hc
    omega
  interval_cases k <;> decide
