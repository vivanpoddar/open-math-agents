import OMAStatements.S_arxiv_2109_07985
import Mathlib

namespace OMA.P_arxiv_2109_07985
open OMA.S_arxiv_2109_07985

theorem map_ne (P : MvPolynomial (Fin 2) ℚ) (hP : P ≠ 0) :
    algebraMap (MvPolynomial (Fin 2) ℚ) K P ≠ 0 := by
  intro h
  apply hP
  apply IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) K
  rw [h, map_zero]

theorem hq : q ≠ 0 := map_ne _ (MvPolynomial.X_ne_zero 0)
theorem ht : t ≠ 0 := map_ne _ (MvPolynomial.X_ne_zero 1)

theorem hq2 : q ^ 2 - 1 ≠ 0 := by
  have : q ^ 2 - 1 = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0 ^ 2 - 1) := by
    simp [q]
  rw [this]
  apply map_ne
  intro h
  have := congrArg (MvPolynomial.eval (fun _ => (2 : ℚ))) h
  norm_num at this

theorem hqt : t ^ 4 + q ^ 6 ≠ 0 := by
  have : t ^ 4 + q ^ 6 =
      algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1 ^ 4 + MvPolynomial.X 0 ^ 6) := by
    simp [q, t]
  rw [this]
  apply map_ne
  intro h
  have := congrArg (MvPolynomial.eval (fun _ => (1 : ℚ))) h
  norm_num at this

end OMA.P_arxiv_2109_07985

open OMA.S_arxiv_2109_07985 OMA.P_arxiv_2109_07985 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2109_07985.main := by
  have q0 := hq
  have t0 := ht
  have qq : q - q⁻¹ ≠ 0 := by
    intro h
    apply hq2
    have : q * (q - q⁻¹) = q ^ 2 - 1 := by field_simp
    rw [← this, h, mul_zero]
  have hq2' : -1 + q ^ 2 ≠ 0 := by
    intro h; apply hq2; linear_combination h
  have hdet0 : 1 + q ^ 6 * t ^ (-4 : ℤ) ≠ 0 := by
    intro h
    apply hqt
    have : t ^ 4 * (1 + q ^ 6 * t ^ (-4 : ℤ)) = t ^ 4 + q ^ 6 := by
      rw [zpow_neg]; field_simp
    rw [← this, h, mul_zero]
  have i2 : qInt (-2) = -(q + q⁻¹) := by
    unfold qInt
    rw [div_eq_iff qq]
    simp only [neg_neg, zpow_neg]
    field_simp
    ring
  have i1 : qInt (-1) = -1 := by
    unfold qInt
    rw [div_eq_iff qq]
    simp only [neg_neg, zpow_neg, zpow_one]
    ring
  have hC : cartanC2 = !![q * t⁻¹ + q⁻¹ * t, -(q + q⁻¹); -1, q ^ 2 * t⁻¹ + q ^ (-2 : ℤ) * t] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cartanC2, deformedCartan, i1, i2, zpow_neg]
  have hD : cartanC2.det = q ^ 3 * t ^ (-2 : ℤ) + q ^ (-3 : ℤ) * t ^ 2 := by
    rw [hC, Matrix.det_fin_two_of]
    simp only [zpow_neg]
    field_simp
    ring
  refine ⟨hC, hD, ?_, ?_⟩
  · rw [hD]
    simp only [zpow_neg]
    field_simp
    ring
  · rw [Matrix.inv_def, hD, hC, Matrix.adjugate_fin_two_of]
    rw [Ring.inverse_eq_inv']
    ext i j
    fin_cases i <;> fin_cases j <;> simp [zpow_neg] <;> field_simp <;> (try ring_nf) <;> (try simp)
