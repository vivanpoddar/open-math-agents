import OMAStatements.S_arxiv_2609_13630
import Mathlib

open OMA.S_arxiv_2609_13630 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_13630.main := by
  intro D₁ D₂ D₃ a b u₁ u₂ u₃ r μ ν hu1 hu2 hu3 hr hμ hν ha hb hN hD1 hD2 hD3
    h₁ h₂ h₃ hh1 hh2 hh3 hA hB
  dsimp only
  have key : gainNumerator D₁ D₂ D₃ h₁ h₂ h₃ - r * gainDenominator h₁ h₂ h₃ =
      -8 * ((h₁ - u₁) ^ 2 * (h₁ + 2 * u₁) + (h₂ - u₂) ^ 2 * (h₂ + 2 * u₂) +
        (h₃ - u₃) ^ 2 * (h₃ + 2 * u₃)) + μ * (h₁ + h₂ - a) + ν * (h₂ + h₃ - b) := by
    unfold gainNumerator gainDenominator at *
    linear_combination (h₁ - u₁) * hD1 + (h₂ - u₂) * hD2 + (h₃ - u₃) * hD3 + hN - μ * ha - ν * hb
  have t1 : 0 ≤ (h₁ - u₁) ^ 2 * (h₁ + 2 * u₁) := mul_nonneg (sq_nonneg _) (by linarith)
  have t2 : 0 ≤ (h₂ - u₂) ^ 2 * (h₂ + 2 * u₂) := mul_nonneg (sq_nonneg _) (by linarith)
  have t3 : 0 ≤ (h₃ - u₃) ^ 2 * (h₃ + 2 * u₃) := mul_nonneg (sq_nonneg _) (by linarith)
  have s1 : μ * (h₁ + h₂ - a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hμ (by linarith)
  have s2 : ν * (h₂ + h₃ - b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hν (by linarith)
  have hDen : 0 < gainDenominator h₁ h₂ h₃ := by unfold gainDenominator; positivity
  have hle : gainNumerator D₁ D₂ D₃ h₁ h₂ h₃ ≤ r * gainDenominator h₁ h₂ h₃ := by linarith
  have hrD : 0 < r * gainDenominator h₁ h₂ h₃ := mul_pos hr hDen
  have hpi := Real.pi_pos
  constructor
  · rw [div_le_div_iff₀ (by positivity) hpi]
    have : max (gainNumerator D₁ D₂ D₃ h₁ h₂ h₃) 0 ≤ r * gainDenominator h₁ h₂ h₃ :=
      max_le hle hrD.le
    nlinarith
  · constructor
    · intro hs
      rw [div_eq_div_iff (by positivity) hpi.ne'] at hs
      have hm : max (gainNumerator D₁ D₂ D₃ h₁ h₂ h₃) 0 = r * gainDenominator h₁ h₂ h₃ := by
        have : max (gainNumerator D₁ D₂ D₃ h₁ h₂ h₃) 0 * Real.pi =
            (r * gainDenominator h₁ h₂ h₃) * Real.pi := by linarith
        exact mul_right_cancel₀ hpi.ne' this
      have hNe : gainNumerator D₁ D₂ D₃ h₁ h₂ h₃ = r * gainDenominator h₁ h₂ h₃ := by
        rcases le_total (gainNumerator D₁ D₂ D₃ h₁ h₂ h₃) 0 with h | h
        · rw [max_eq_right h] at hm; linarith
        · rwa [max_eq_left h] at hm
      have z1 : (h₁ - u₁) ^ 2 * (h₁ + 2 * u₁) = 0 := by linarith
      have z2 : (h₂ - u₂) ^ 2 * (h₂ + 2 * u₂) = 0 := by linarith
      have z3 : (h₃ - u₃) ^ 2 * (h₃ + 2 * u₃) = 0 := by linarith
      have fix : ∀ h u : ℝ, 0 ≤ h → 0 ≤ u → (h - u) ^ 2 * (h + 2 * u) = 0 → h = u := by
        intro h u hh hu hz
        rcases mul_eq_zero.mp hz with h1 | h1
        · have := pow_eq_zero_iff (two_ne_zero) |>.mp h1; linarith
        · linarith
      exact ⟨fix _ _ hh1 hu1 z1, fix _ _ hh2 hu2 z2, fix _ _ hh3 hu3 z3⟩
    · rintro ⟨rfl, rfl, rfl⟩
      have hNu : gainNumerator D₁ D₂ D₃ h₁ h₂ h₃ = r * gainDenominator h₁ h₂ h₃ := hN
      rw [hNu, max_eq_left hrD.le]
      field_simp
