import OMAStatements.S_mo_215491
import Mathlib

open OMA.S_mo_215491 in
theorem OMA.solution : type_of% @OMA.S_mo_215491.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp0 hp1 x hx
    obtain ⟨hx0, hx1⟩ := hx
    simp only [A1]
    have hd : 0 < 1 - (1 - p) * x := by nlinarith
    refine ⟨⟨div_nonneg (by linarith) hd.le, (div_le_one hd).mpr (by nlinarith)⟩, ?_⟩
    have e : 1 - (1 - p) * ((1 - x) / (1 - (1 - p) * x)) = p / (1 - (1 - p) * x) := by
      field_simp
      ring
    have hd' : 1 - (1 - p) * x ≠ 0 := hd.ne'
    have hp' : p ≠ 0 := hp0.ne'
    have hd'' : 1 - x + x * p ≠ 0 := by
      intro h
      apply hd'
      linarith
    rw [e, div_eq_iff (div_ne_zero hp' hd')]
    have key : (1 : ℝ) - (1 - x) / (1 - (1 - p) * x)
        = ((1 - (1 - p) * x) - (1 - x)) / (1 - (1 - p) * x) := by
      rw [eq_div_iff hd', sub_mul, div_mul_cancel₀ _ hd']
      ring
    rw [key, mul_div_assoc']
    congr 1
    ring
  · intro n hn x hx
    obtain ⟨hx0, hx1⟩ := hx
    have hn0 : n ≠ 0 := hn.ne'
    have hinv : (0 : ℝ) ≤ 1 / n := le_of_lt (one_div_pos.mpr hn)
    simp only [A2]
    have h1x : 0 ≤ 1 - x := by linarith
    have h1x' : 1 - x ≤ 1 := by linarith
    have hu0 : 0 ≤ (1 - x) ^ (1 / n) := Real.rpow_nonneg h1x _
    have hu1 : (1 - x) ^ (1 / n) ≤ 1 := Real.rpow_le_one h1x h1x' hinv
    have hv0 : 0 ≤ (1 - (1 - x) ^ (1 / n)) ^ n := Real.rpow_nonneg (by linarith) _
    have hv1 : (1 - (1 - x) ^ (1 / n)) ^ n ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) hn.le
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    have e1 : (1 : ℝ) - (1 - (1 - (1 - x) ^ (1 / n)) ^ n) = (1 - (1 - x) ^ (1 / n)) ^ n := by ring
    rw [e1, one_div, Real.rpow_rpow_inv (by rw [← one_div]; linarith) hn0, sub_sub_cancel,
      Real.rpow_inv_rpow h1x hn0]
    ring
  · intro n hn x hx
    obtain ⟨hx0, hx1⟩ := hx
    have hn0 : n ≠ 0 := hn.ne'
    have hinv : (0 : ℝ) ≤ 1 / n := le_of_lt (one_div_pos.mpr hn)
    simp only [A3]
    have hxn0 : 0 ≤ x ^ n := Real.rpow_nonneg hx0 _
    have hxn1 : x ^ n ≤ 1 := Real.rpow_le_one hx0 hx1 hn.le
    have hw0 : 0 ≤ (1 - x ^ n) ^ (1 / n) := Real.rpow_nonneg (by linarith) _
    have hw1 : (1 - x ^ n) ^ (1 / n) ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) hinv
    refine ⟨⟨hw0, hw1⟩, ?_⟩
    rw [one_div, Real.rpow_inv_rpow (by linarith) hn0, sub_sub_cancel, Real.rpow_rpow_inv hx0 hn0]
