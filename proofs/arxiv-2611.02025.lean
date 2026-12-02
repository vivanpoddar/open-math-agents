import OMAStatements.S_arxiv_2611_02025
import Mathlib

open OMA.S_arxiv_2611_02025 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_02025.main := by
  intro ε hε
  dsimp only
  set a := Real.sqrt (ε - 2) with hadef
  set s := Real.sqrt 2 with hsdef
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs1 : 1 ≤ s := by nlinarith
  set c := a / s with hcdef
  have hc0 : 0 < c := div_pos ha hs0
  have hcsq : c ^ 2 = a ^ 2 / 2 := by rw [hcdef, div_pow, hs2]
  have hsa : s * a = 2 * c := by
    rw [hcdef]; field_simp; nlinarith [hs2]
  have hca : c ≤ a := by rw [hcdef, div_le_iff₀ hs0]; nlinarith
  have hca2 : a / 2 ≤ c := by nlinarith
  have hFc : F a c c = s * a := by
    unfold F
    have h0 : a ^ 2 - c ^ 2 - c ^ 2 = 0 := by rw [hcsq]; ring
    rw [h0, max_self, zero_div, add_zero, hsa]; ring
  have hΦc : Φ₁ a c = s * a := by
    unfold Φ₁
    have h0 : a ^ 2 - c ^ 2 = c ^ 2 := by rw [hcsq]; ring
    rw [h0, Real.sqrt_sq hc0.le, hsa]; ring
  refine ⟨⟨⟨c, Set.mem_Ici.mpr hc0.le, hFc⟩, ?_⟩, hFc, ⟨⟨c, ⟨hc0.le, hca⟩, hΦc⟩, ?_⟩, hΦc⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hz0 : 0 ≤ z := hz
    show s * a ≤ F a c z
    unfold F
    rw [hsa]
    have hnum : a ^ 2 - c ^ 2 - z ^ 2 = c ^ 2 - z ^ 2 := by rw [hcsq]; ring
    rw [hnum]
    rcases le_or_gt c z with h1 | h1
    · have hm : max (c ^ 2 - z ^ 2) 0 = 0 := max_eq_right (by nlinarith)
      rw [hm, zero_div, add_zero]; linarith
    · have hm : max (c ^ 2 - z ^ 2) 0 = c ^ 2 - z ^ 2 := max_eq_left (by nlinarith)
      rw [hm]
      rcases le_or_gt (a / 2) z with h2 | h2
      · have hz' : 0 < z := by linarith
        rw [max_eq_left h2]
        have : c ≤ z + (c ^ 2 - z ^ 2) / z := by
          rw [← sub_nonneg]
          have e : z + (c ^ 2 - z ^ 2) / z - c = c * (c - z) / z := by field_simp; ring
          rw [e]; exact div_nonneg (mul_nonneg hc0.le (by linarith)) hz'.le
        linarith
      · rw [max_eq_right h2.le]
        have : c ≤ z + (c ^ 2 - z ^ 2) / (a / 2) := by
          rw [← sub_nonneg]
          have e : z + (c ^ 2 - z ^ 2) / (a / 2) - c = (a * z + a ^ 2 - 2 * z ^ 2 - a * c) / a := by
            rw [hcsq]; field_simp; ring
          rw [e]
          apply div_nonneg _ ha.le
          nlinarith
        linarith
  · rintro _ ⟨z, ⟨hz0, hza⟩, rfl⟩
    unfold Φ₁
    set w := Real.sqrt (a ^ 2 - z ^ 2) with hw
    have hw0 : 0 ≤ w := Real.sqrt_nonneg _
    have hw2 : w ^ 2 = a ^ 2 - z ^ 2 := Real.sq_sqrt (by nlinarith)
    have hpos : 0 ≤ z + w + s * a := by positivity
    nlinarith [sq_nonneg (z - w), hs2]
