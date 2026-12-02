import OMAStatements.S_arxiv_2302_14043
import Mathlib

open scoped RealInnerProductSpace

open OMA.S_arxiv_2302_14043 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_14043.main := by
  refine ⟨?_, ?_⟩
  · intro E _ _ g ω γ x xh hS
    constructor
    · intro k xs
      rw [(hS k).1]
      simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
        inner_smul_left, inner_smul_right, real_inner_comm, RCLike.conj_to_real]
      ring
    · intro k
      rw [(hS (k + 1)).2, (hS (k + 1)).1, (hS k).2]
      simp only [smul_sub]
      abel
  · intro L μ δ ω hL hμ hδ hω hω'
    have h4 : 4 * ω * L ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hω'; linarith
    have h4n : 0 ≤ 4 * ω * L := by positivity
    have hsq : 16 * ω ^ 2 * L ^ 2 ≤ 1 := by nlinarith
    have hμL : ω * μ ≤ ω * L := mul_le_mul_of_nonneg_left hμ hω
    constructor
    · nlinarith [mul_nonneg (mul_nonneg hω hω) hδ]
    · nlinarith [mul_nonneg (mul_nonneg hω hω) hδ]
