import OMAStatements.S_arxiv_2010_08343
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2010_08343.main := by
  intro F _ _ k r A
  dsimp only
  constructor
  · intro y
    refine ⟨Sum.elim 0 y, ?_⟩
    rw [fromCols_mulVec_sumElim, mulVec_zero, one_mulVec, zero_add]
  · intro c
    constructor
    · intro hc
      refine ⟨c ∘ Sum.inl, ?_⟩
      rw [fromCols_mulVec, neg_mulVec, one_mulVec] at hc
      have h1 : Aᵀ *ᵥ (c ∘ Sum.inl) = c ∘ Sum.inr := neg_add_eq_zero.mp hc
      rw [vecMul_fromCols, vecMul_one, ← mulVec_transpose, h1]
      ext (i | j) <;> rfl
    · rintro ⟨x, rfl⟩
      rw [vecMul_fromCols, vecMul_one, fromCols_mulVec_sumElim, neg_mulVec, one_mulVec,
        mulVec_transpose, neg_add_cancel]
