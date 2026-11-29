import OMAStatements.S_oeis_a215056
import Mathlib

open OMA.S_oeis_a215056

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a215056.main) := by
  intro h
  have h0 := h (fun _ => 1) (by intro i; norm_num) (fun i => decide (i.val < 25))
    (fun i => decide (i.val < 24 ∨ i.val = 25)) (by unfold IsZeroOf form; decide)
    (by unfold IsZeroOf form; decide)
  rcases h0 with h1 | h1
  · have h2 := congrFun h1 ⟨24, by norm_num⟩
    simp at h2
  · have h2 := congrFun h1 ⟨0, by norm_num⟩
    simp [OMA.S_oeis_a215056.compl] at h2
