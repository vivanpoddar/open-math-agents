import OMAStatements.S_arxiv_1910_02916
import Mathlib

namespace OMA.P_arxiv_1910_02916
open OMA.S_arxiv_1910_02916

theorem key_small (c1 c2 c3 : ℝ) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3)
    (hV : vol c1 c2 c3 ≤ 3) :
    gain c1 c2 c3 ≤ 2 * vol c1 c2 c3 + vol c1 c2 c3 ^ 2 / 3 := by
  unfold gain vol at *
  have w0 : 0 ≤ c3 ^ 3 := pow_nonneg h3 3
  have y0 : 0 ≤ c2 ^ 2 := sq_nonneg c2
  have hy : c2 ^ 2 ≤ 1 := by nlinarith
  have hc2 : c2 ≤ 1 := by nlinarith
  have hw : c3 ^ 3 ≤ 3 := by nlinarith
  have e2 : 4 * c2 ^ 3 ≤ 6 * c2 ^ 2 := by nlinarith [mul_nonneg y0 (by linarith : (0:ℝ) ≤ 1 - c2)]
  have e3 : c3 ^ 6 ≤ 2 * c3 ^ 3 + c3 ^ 6 / 3 := by
    have : c3 ^ 6 = (c3 ^ 3) ^ 2 := by ring
    rw [this]; nlinarith [mul_nonneg w0 (by linarith : (0:ℝ) ≤ 3 - c3 ^ 3)]
  nlinarith [mul_nonneg h1 y0, mul_nonneg h1 w0, mul_nonneg y0 w0]

theorem key_large (c1 c2 c3 : ℝ) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3)
    (hV : 3 ≤ vol c1 c2 c3) : gain c1 c2 c3 ≤ vol c1 c2 c3 ^ 2 := by
  have w0 : 0 ≤ c3 ^ 3 := pow_nonneg h3 3
  have y0 : 0 ≤ c2 ^ 2 := sq_nonneg c2
  set V := vol c1 c2 c3 with hVdef
  have hVe : V = 3 * c1 + 3 * c2 ^ 2 + c3 ^ 3 := rfl
  have t1 : 6 * c1 + 3 * c1 ^ 2 ≤ 3 * c1 * V := by
    nlinarith [mul_nonneg h1 (by nlinarith : (0:ℝ) ≤ V - 2 - c1)]
  have t2 : 4 * c2 ^ 3 + 3 * c2 ^ 4 ≤ 3 * c2 ^ 2 * V := by
    have : 4 * c2 + 3 * c2 ^ 2 ≤ 3 * V := by
      rcases le_total c2 (3 / 2) with h | h
      · nlinarith
      · nlinarith
    nlinarith [mul_nonneg y0 (by linarith : (0:ℝ) ≤ 3 * V - 4 * c2 - 3 * c2 ^ 2)]
  have t3 : c3 ^ 6 ≤ c3 ^ 3 * V := by
    have : c3 ^ 6 = c3 ^ 3 * c3 ^ 3 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left (by nlinarith) w0
  have : gain c1 c2 c3 = (6 * c1 + 3 * c1 ^ 2) + (4 * c2 ^ 3 + 3 * c2 ^ 4) + c3 ^ 6 := by
    unfold gain; ring
  rw [this]
  nlinarith

end OMA.P_arxiv_1910_02916

open OMA.S_arxiv_1910_02916 OMA.P_arxiv_1910_02916 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_02916.main := by
  intro δ hδ
  have hs : Real.sqrt (9 + 3 * δ) ^ 2 = 9 + 3 * δ := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ Real.sqrt (9 + 3 * δ) := Real.sqrt_nonneg _
  have hs3 : 3 ≤ Real.sqrt (9 + 3 * δ) := by nlinarith
  have hr6 : (δ ^ ((1:ℝ) / 6)) ^ 6 = δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]; norm_num
  have hr3 : (δ ^ ((1:ℝ) / 6)) ^ 3 = Real.sqrt δ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le]; norm_num
  have hr0 : 0 ≤ δ ^ ((1:ℝ) / 6) := Real.rpow_nonneg hδ.le _
  have p2 : δ ≤ gain ((Real.sqrt (9 + 3 * δ) - 3) / 3) 0 0 ∧
      vol ((Real.sqrt (9 + 3 * δ) - 3) / 3) 0 0 = Real.sqrt (9 + 3 * δ) - 3 := by
    unfold gain vol; constructor
    · nlinarith
    · ring
  have p3 : δ ≤ gain 0 0 (δ ^ ((1:ℝ) / 6)) ∧ vol 0 0 (δ ^ ((1:ℝ) / 6)) = Real.sqrt δ := by
    unfold gain vol; constructor
    · rw [hr6]; norm_num
    · rw [hr3]; ring
  refine ⟨?_, p2, p3⟩
  apply IsLeast.csInf_eq
  constructor
  · rcases le_total (Real.sqrt (9 + 3 * δ) - 3) (Real.sqrt δ) with h | h
    · rw [min_eq_left h]
      exact ⟨_, 0, 0, by linarith, le_refl _, le_refl _, p2.1, p2.2.symm⟩
    · rw [min_eq_right h]
      exact ⟨0, 0, _, le_refl _, le_refl _, hr0, p3.1, p3.2.symm⟩
  · rintro v ⟨c1, c2, c3, h1, h2, h3, hg, rfl⟩
    have hV0 : 0 ≤ vol c1 c2 c3 := by
      unfold vol; have := pow_nonneg h3 3; positivity
    by_cases hV : vol c1 c2 c3 ≤ 3
    · have k := key_small c1 c2 c3 h1 h2 h3 hV
      apply min_le_of_left_le
      by_contra hc
      push_neg at hc
      nlinarith
    · have k := key_large c1 c2 c3 h1 h2 h3 (by linarith)
      apply min_le_of_right_le
      calc Real.sqrt δ ≤ Real.sqrt (vol c1 c2 c3 ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = vol c1 c2 c3 := Real.sqrt_sq hV0
