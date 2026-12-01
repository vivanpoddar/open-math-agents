import OMAStatements.S_mo_153004
import Mathlib

open MeasureTheory Set

namespace OMA.P_mo_153004

theorem deriv_part (x y : ℝ) (hy : 0 < y) :
    HasDerivAt (OMA.S_mo_153004.green x y) (y / (Real.pi * (x ^ 2 + y ^ 2))) 0 := by
  have hA : HasDerivAt (fun t : ℝ => x ^ 2 + (y + t) ^ 2) (2 * y) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_add y).pow 2).const_add (x ^ 2)
    exact this.congr_deriv (by simp)
  have hB : HasDerivAt (fun t : ℝ => x ^ 2 + (y - t) ^ 2) (-(2 * y)) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_sub y).pow 2).const_add (x ^ 2)
    exact this.congr_deriv (by simp)
  have hpos : (0 : ℝ) < x ^ 2 + y ^ 2 := by positivity
  have hA0 : x ^ 2 + (y + 0) ^ 2 ≠ 0 := by rw [add_zero]; exact hpos.ne'
  have hB0 : x ^ 2 + (y - 0) ^ 2 ≠ 0 := by rw [sub_zero]; exact hpos.ne'
  have hlA := hA.log hA0
  have hlB := hB.log hB0
  have hd := (hlA.sub hlB).div_const (4 * Real.pi)
  unfold OMA.S_mo_153004.green
  refine hd.congr_deriv ?_
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [add_zero, sub_zero]
  field_simp
  ring

theorem inner_bound (x : ℝ) (hx : 0 < x) :
    ENNReal.ofReal (1 / Real.pi) ≤
      ∫⁻ y, ENNReal.ofReal (x / (Real.pi * (y ^ 2 + x ^ 2))) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmeas : Measurable (fun y : ℝ => ENNReal.ofReal (x / (Real.pi * (y ^ 2 + x ^ 2)))) := by
    fun_prop
  calc ENNReal.ofReal (1 / Real.pi)
      = ∫⁻ _ in Icc (-x) x, ENNReal.ofReal (1 / (2 * Real.pi * x)) := by
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
        ring
    _ ≤ ∫⁻ y in Icc (-x) x, ENNReal.ofReal (x / (Real.pi * (y ^ 2 + x ^ 2))) := by
        apply setLIntegral_mono hmeas
        intro y hy
        apply ENNReal.ofReal_le_ofReal
        obtain ⟨h1, h2⟩ := hy
        have hy2 : y ^ 2 ≤ x ^ 2 := by nlinarith
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
    _ ≤ ∫⁻ y, ENNReal.ofReal (x / (Real.pi * (y ^ 2 + x ^ 2))) := setLIntegral_le_lintegral _ _

end OMA.P_mo_153004

theorem OMA.solution : type_of% @OMA.S_mo_153004.main := by
  refine ⟨fun x y hy => OMA.P_mo_153004.deriv_part x y hy, ?_⟩
  have hmeas : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (p.1 / (Real.pi * (p.2 ^ 2 + p.1 ^ 2)))) := by
    fun_prop
  rw [Measure.volume_eq_prod, setLIntegral_prod _ hmeas.aemeasurable]
  simp only [Measure.restrict_univ]
  apply eq_top_iff.2
  have hpi : 0 < Real.pi := Real.pi_pos
  calc (⊤ : ENNReal) = ∫⁻ _ in Ioi (0 : ℝ), ENNReal.ofReal (1 / Real.pi) := by
        rw [setLIntegral_const, Real.volume_Ioi, ENNReal.mul_top]
        exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
    _ ≤ ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y, ENNReal.ofReal (x / (Real.pi * (y ^ 2 + x ^ 2))) := by
        apply setLIntegral_mono (hmeas.lintegral_prod_right')
        intro x hx
        exact OMA.P_mo_153004.inner_bound x hx
