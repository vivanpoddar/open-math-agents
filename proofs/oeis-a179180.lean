import OMAStatements.S_oeis_a179180
import Mathlib

open OMA.S_oeis_a179180

theorem OMA.solution : type_of% @OMA.S_oeis_a179180.main := by
  intro n
  unfold a b
  rw [Finset.sum_range_succ', Nat.zeckendorf_zero, List.length_nil, add_zero,
    ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr (by simp) fun k _ => ?_
  rw [add_comm]
