import OMAStatements.S_arxiv_2401_10507
import Mathlib

open OMA.S_arxiv_2401_10507 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2401_10507.main := by
  intro n
  have nsq : ∀ (c : ℝ) (v : EuclideanSpace ℝ (Fin n)), ‖c • v‖ ^ 2 = c ^ 2 * ‖v‖ ^ 2 := by
    intro c v
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have hr : 0 ≤ ‖x‖ ^ 2 := by positivity
    have hD : 0 < 4 + ‖x‖ ^ 2 := by linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [P]
      rw [nsq]
      field_simp
      ring
    · refine ⟨4 / (4 + ‖x‖ ^ 2), by positivity, ?_, ?_⟩
      · rw [div_le_one hD]; linarith
      · simp only [P, smul_zero, add_zero]
        refine Prod.ext ?_ rfl
        simp only
        field_simp
        ring
    · intro h
      have h1 := congrArg Prod.fst h
      simp only [P] at h1
      rw [div_eq_iff hD.ne'] at h1
      linarith
    · intro s hs hne
      simp only [smul_zero, add_zero] at hs hne ⊢
      rw [nsq] at hs
      have hs' : s * (s * (4 + ‖x‖ ^ 2) - 4) = 0 := by linear_combination hs
      rcases mul_eq_zero.mp hs' with h0 | h0
      · exfalso; apply hne; subst h0; simp
      · have hsv : s = 4 / (4 + ‖x‖ ^ 2) := by
          rw [eq_div_iff hD.ne']; linarith
        simp only [P]
        refine Prod.ext ?_ ?_
        · simp only; rw [hsv]; field_simp; ring
        · simp only; rw [hsv]
    · simp only [sigma, P]
      rw [smul_smul]
      have : 2 / (1 + (4 - ‖x‖ ^ 2) / (4 + ‖x‖ ^ 2)) * (4 / (4 + ‖x‖ ^ 2)) = 1 := by
        field_simp
        ring
      rw [this, one_smul]
  · rintro ⟨t, v⟩ hy hne
    simp only at hy
    have ht : t ≠ -1 := by
      intro h
      apply hne
      subst h
      have : ‖v‖ ^ 2 = 0 := by linarith
      have hv : v = 0 := by simpa using this
      rw [hv]
    have ht1 : 0 < 1 + t := by
      have : -1 ≤ t := by nlinarith [sq_nonneg ‖v‖, sq_nonneg (t + 1)]
      rcases this.lt_or_eq with h | h
      · linarith
      · exact absurd h.symm ht
    refine ⟨⟨2 / (1 + t), ?_⟩, ?_⟩
    · simp only [sigma, smul_zero, add_zero]
      refine Prod.ext ?_ rfl
      simp only
      field_simp
      ring
    · simp only [sigma, P]
      rw [nsq]
      have hv2 : ‖v‖ ^ 2 = 1 - t ^ 2 := by linarith
      rw [hv2]
      have hD : 4 + (2 / (1 + t)) ^ 2 * (1 - t ^ 2) = 8 / (1 + t) := by
        field_simp
        ring
      rw [hD]
      refine Prod.ext ?_ ?_
      · simp only
        field_simp
        ring
      · simp only
        rw [smul_smul]
        have : 4 / (8 / (1 + t)) * (2 / (1 + t)) = 1 := by
          field_simp
          ring
        rw [this, one_smul]
  · intro x t ht1 ht2
    have hr : 0 ≤ ‖x‖ ^ 2 := by positivity
    have hD : 0 < 4 + ‖x‖ ^ 2 := by linarith
    have hT : 0 < 1 + t := by linarith
    simp only [P]
    rw [div_le_iff₀ hD, div_le_iff₀ hT]
    constructor <;> intro h <;> nlinarith
