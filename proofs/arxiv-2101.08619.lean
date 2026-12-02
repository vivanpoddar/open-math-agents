import OMAStatements.S_arxiv_2101_08619
import Mathlib

open OMA.S_arxiv_2101_08619 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2101_08619.main := by
  intro V G negative k ⟨side, hside⟩
  constructor
  · rintro ⟨f, fl, hf⟩
    refine ⟨f, fl, fun u v huv => ⟨?_, (hf u v huv).2⟩⟩
    have h1 := (hf u v huv).1
    simp only [if_true] at h1 ⊢
    intro h
    exact h1 (congrArg Prod.fst h)
  · rintro ⟨f, fl, hf⟩
    refine ⟨fun u => (side u, (f u).2), fl, fun u v huv => ⟨?_, (hf u v huv).2⟩⟩
    simp only [if_true]
    exact hside u v huv
