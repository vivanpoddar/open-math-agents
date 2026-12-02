import OMAStatements.S_arxiv_2203_10025
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_10025.main := by
  intro k u a hk hu ha
  have hC : 0 < 1 + a * u := by positivity
  have hB : 0 < 1 + (1 + u) * a := by positivity
  have hM : (1 + u) / (1 + a * u) ^ k * (1 + (1 + u) * a) ^ (k - 1) =
      (1 + u) / (1 + (1 + u) * a) * ((1 + (1 + u) * a) / (1 + a * u)) ^ k := by
    rw [Real.rpow_sub_one hB.ne', Real.div_rpow hB.le hC.le]
    field_simp
  have hr1 : 1 ≤ (1 + (1 + u) * a) / (1 + a * u) := by
    rw [le_div_iff₀ hC]; nlinarith
  have hr2 : (1 + (1 + u) * a) / (1 + a * u) ≤ 1 + a := by
    rw [div_le_iff₀ hC]; nlinarith [mul_nonneg (mul_nonneg ha.le ha.le) hu]
  have hp1 : 1 ≤ ((1 + (1 + u) * a) / (1 + a * u)) ^ k := Real.one_le_rpow hr1 hk
  have hp2 : ((1 + (1 + u) * a) / (1 + a * u)) ^ k ≤ (1 + a) ^ k :=
    Real.rpow_le_rpow (by positivity) hr2 hk
  have hq1 : 1 / (1 + a) ≤ (1 + u) / (1 + (1 + u) * a) := by
    rw [div_le_div_iff₀ (by positivity) hB]; nlinarith [mul_nonneg ha.le hu]
  have hq2 : (1 + u) / (1 + (1 + u) * a) ≤ 1 / a := by
    rw [div_le_div_iff₀ hB ha]; nlinarith
  rw [hM]
  constructor
  · calc 1 / (1 + a) ≤ (1 + u) / (1 + (1 + u) * a) := hq1
      _ = (1 + u) / (1 + (1 + u) * a) * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp1 (by positivity)
  · calc _ ≤ 1 / a * (1 + a) ^ k := mul_le_mul hq2 hp2 (by positivity) (by positivity)
      _ = (1 + a) ^ k / a := by ring
