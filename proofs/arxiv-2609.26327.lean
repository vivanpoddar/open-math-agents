import OMAStatements.S_arxiv_2609_26327
import Mathlib

namespace OMA.H2609

lemma cubic (a b c d x : ℝ) :
    HasDerivAt (fun y => a * y ^ 3 + b * y ^ 2 + c * y + d) (3 * a * x ^ 2 + 2 * b * x + c) x := by
  have h := ((((hasDerivAt_pow 3 x).const_mul a).add ((hasDerivAt_pow 2 x).const_mul b)).add
    ((hasDerivAt_id' x).const_mul c)).add_const d
  exact h.congr_deriv (by norm_num <;> ring)

end OMA.H2609

open OMA.S_arxiv_2609_26327 OMA.H2609 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_26327.main := by
  intro δ β₂ γ₂ α₂ γ₁ β₁ α₁ hδ hβ₂ hγ₂ hα₂ hγ₁
  set C0 := β₂ / (4 * γ₂) with hC0
  have hg : (fun M => f δ β₂ γ₂ M C0) =
      fun x => β₂ * x ^ 3 + (β₂ * δ - β₂) * x ^ 2 + (γ₂ * C0 - δ * β₂) * x + δ * γ₂ * C0 := by
    funext x; unfold f; ring
  have hdg : deriv (fun M => f δ β₂ γ₂ M C0) =
      fun x => 0 * x ^ 3 + (3 * β₂) * x ^ 2 + (2 * (β₂ * δ - β₂)) * x + (γ₂ * C0 - δ * β₂) := by
    funext x; rw [hg, (cubic _ _ _ _ x).deriv]; ring
  have hfC : (fun C => f δ β₂ γ₂ (1 / 2) C) =
      fun x => 0 * x ^ 3 + 0 * x ^ 2 + ((1 / 2 + δ) * γ₂) * x + (1 / 2 + δ) * (β₂ / 4 - β₂ / 2) := by
    funext x; unfold f; ring
  have hH : H δ β₁ β₂ γ₁ γ₂ α₁ α₂ =
      fun x => γ₁ * x ^ 3 + (β₁ - α₂ + δ * γ₁ - γ₁) * x ^ 2 +
        (β₁ * δ - β₁ + α₂ - δ * γ₁ + α₁ * γ₂ / β₂) * x + (-(β₁ * δ) + α₁ * γ₂ * δ / β₂) := by
    funext x; unfold H; ring
  have hdH : deriv (H δ β₁ β₂ γ₁ γ₂ α₁ α₂) (1 / 2) =
      3 * γ₁ * (1 / 2) ^ 2 + 2 * (β₁ - α₂ + δ * γ₁ - γ₁) * (1 / 2) +
        (β₁ * δ - β₁ + α₂ - δ * γ₁ + α₁ * γ₂ / β₂) := by
    rw [hH, (cubic _ _ _ _ _).deriv]
  have hγ₂' : γ₂ ≠ 0 := hγ₂.ne'
  have hβ₂' : β₂ ≠ 0 := hβ₂.ne'
  have hs : (0 : ℝ) < 2 * δ + 1 := by linarith
  refine ⟨⟨?_, ?_, ?_, by positivity, ?_, by positivity⟩, ⟨?_, ?_⟩, ?_⟩
  · unfold f; rw [hC0]; field_simp; ring
  · rw [hdg]; simp only; rw [hC0]; field_simp; ring
  · rw [hfC, (cubic _ _ _ _ _).deriv]; ring
  · rw [hdg, (cubic _ _ _ _ _).deriv]; ring
  · unfold snBeta
    have : (1 / 2 + δ) ≠ 0 := by positivity
    field_simp
    ring
  · intro h1 h2
    rw [hdH] at h2
    rw [hH] at h1
    simp only at h1
    rw [eq_div_iff (by positivity)]
    linear_combination (2 * (1 + 2 * δ)) * h2 - 4 * h1
  · rw [hH]
    simp only
    have ht : α₁ * γ₂ / β₂ * β₂ = α₁ * γ₂ := by field_simp
    constructor
    · intro h
      rw [eq_div_iff (by positivity)]
      linear_combination (8 * β₂) * h - 4 * (2 * δ + 1) * ht
    · intro h
      rw [h]
      field_simp
      ring
