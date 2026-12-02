import OMAStatements.S_arxiv_2603_26626
import Mathlib

open OMA.S_arxiv_2603_26626 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2603_26626.main := by
  intro G _ n a b c hn
  have h1 : ∀ x y : G, gcomm (x * y) c = gconj x (gcomm y c) * gcomm x c := by
    intro x y
    simp only [gcomm, gconj]
    group
  refine ⟨h1 a b, ?_⟩
  clear hn
  induction n with
  | zero => simp [gcomm, gconj]
  | succ k ih =>
    rw [pow_succ, h1, ih, List.range_succ, List.reverse_append]
    simp
