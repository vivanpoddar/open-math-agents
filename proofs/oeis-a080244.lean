import OMAStatements.S_oeis_a080244
import Mathlib

namespace OMA.P080244

open PowerSeries OMA.S_oeis_a080244

lemma hR0 : constantCoeff (R - 1) = 0 := by
  simp [R]

lemma hsub : HasSubst (R - 1) := HasSubst.of_constantCoeff_zero' hR0

lemma hone : (1 : PowerSeries ℚ).subst (R - 1) = 1 := by
  rw [← coe_substAlgHom hsub]
  exact map_one _

lemma hS : S ^ 2 = R := by
  have h2 : (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) ^ 2 = 1 + X := by
    rw [pow_two, ← PowerSeries.binomialSeries_add]
    have h := PowerSeries.binomialSeries_nat (R := ℚ) (A := ℚ) 1
    norm_num at h ⊢
    exact h
  unfold S
  rw [← subst_pow hsub, h2, subst_add hsub, subst_X hsub, hone]
  ring

lemma hS0 : constantCoeff S = 1 := by
  have e : PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) = 1 + (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) := by ring
  have hz : constantCoeff ((PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1).subst (R - 1)) = 0 :=
    constantCoeff_subst_eq_zero hR0 _ (by simp)
  unfold S
  rw [e, subst_add hsub, hone, map_add, hz]
  simp

lemma dOfNat (m : ℕ) [m.AtLeastTwo] : derivative ℚ (ofNat(m) : PowerSeries ℚ) = 0 := by
  rw [← Nat.cast_ofNat (R := PowerSeries ℚ)]
  exact Derivation.map_natCast _ _

lemma dR : derivative ℚ (1 + 6 * X + X ^ 2 : PowerSeries ℚ) = 6 + 2 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

/-- The differential equation 2 R S' = R' S, with every product written through monomials. -/
lemma hSode : C (2 : ℚ) * derivative ℚ S + C (12 : ℚ) * (derivative ℚ S * X ^ 1)
    + C (2 : ℚ) * (derivative ℚ S * X ^ 2) - C (6 : ℚ) * S - C (2 : ℚ) * (S * X ^ 1) = 0 := by
  have h1 := congrArg (derivative ℚ) hS
  have h2 := hS
  unfold R at h1 h2
  rw [dR] at h1
  simp only [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h1
  push_cast at h1
  simp only [map_ofNat]
  linear_combination S * h1 - (2 * derivative ℚ S) * h2

/-- The series whose coefficients define the sequence. -/
noncomputable def F : PowerSeries ℚ :=
  (-1 - X + 2 * X ^ 2 + S) * (2 + 2 * X + 2 * X ^ 2 - 2 * X ^ 3 : PowerSeries ℚ)⁻¹

lemma a_eq (j : ℕ) : a j = coeff j F := rfl

lemma hD0 : constantCoeff (2 + 2 * X + 2 * X ^ 2 - 2 * X ^ 3 : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X]
  norm_num

lemma hF : (2 + 2 * X + 2 * X ^ 2 - 2 * X ^ 3) * F = -1 - X + 2 * X ^ 2 + S := by
  unfold F
  rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ hD0, mul_one]

/-- The same relation with every product written through monomials. -/
lemma hFm : C (2 : ℚ) * F + C (2 : ℚ) * (F * X ^ 1) + C (2 : ℚ) * (F * X ^ 2)
    - C (2 : ℚ) * (F * X ^ 3) - (X ^ 2 * C (2 : ℚ) - X ^ 1 * C (1 : ℚ) - C (1 : ℚ) + S) = 0 := by
  simp only [map_ofNat, map_one]
  linear_combination hF

lemma s0 : coeff 0 S = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply]
  exact hS0

lemma s1 : coeff 1 S = 3 := by
  have h := congrArg (coeff 0) hSode
  simp only [map_add, map_sub, map_neg, map_zero, coeff_C_mul, coeff_mul_X_pow', coeff_mul_C,
    coeff_X_pow, coeff_C, coeff_derivative] at h
  norm_num [s0] at h
  linarith

lemma s2 : coeff 2 S = -4 := by
  have h := congrArg (coeff 1) hSode
  simp only [map_add, map_sub, map_neg, map_zero, coeff_C_mul, coeff_mul_X_pow', coeff_mul_C,
    coeff_X_pow, coeff_C, coeff_derivative] at h
  norm_num [s0, s1] at h
  linarith

lemma s3 : coeff 3 S = 12 := by
  have h := congrArg (coeff 2) hSode
  simp only [map_add, map_sub, map_neg, map_zero, coeff_C_mul, coeff_mul_X_pow', coeff_mul_C,
    coeff_X_pow, coeff_C, coeff_derivative] at h
  norm_num [s0, s1, s2] at h
  linarith

lemma s4 : coeff 4 S = -44 := by
  have h := congrArg (coeff 3) hSode
  simp only [map_add, map_sub, map_neg, map_zero, coeff_C_mul, coeff_mul_X_pow', coeff_mul_C,
    coeff_X_pow, coeff_C, coeff_derivative] at h
  norm_num [s0, s1, s2, s3] at h
  linarith

lemma s5 : coeff 5 S = 180 := by
  have h := congrArg (coeff 4) hSode
  simp only [map_add, map_sub, map_neg, map_zero, coeff_C_mul, coeff_mul_X_pow', coeff_mul_C,
    coeff_X_pow, coeff_C, coeff_derivative] at h
  norm_num [s0, s1, s2, s3, s4] at h
  linarith

lemma s6 : coeff 6 S = -788 := by
  have h := congrArg (coeff 5) hSode
  simp only [map_add, map_sub, map_neg, map_zero, coeff_C_mul, coeff_mul_X_pow', coeff_mul_C,
    coeff_X_pow, coeff_C, coeff_derivative] at h
  norm_num [s0, s1, s2, s3, s4, s5] at h
  linarith

lemma g0 : coeff 0 F = 0 := by
  have h := congrArg (coeff 0) hFm
  simp only [map_add, map_sub, map_neg, map_zero, coeff_C_mul, coeff_mul_X_pow', coeff_mul_C,
    coeff_X_pow, coeff_C, coeff_derivative] at h
  norm_num [s0] at h
  rw [coeff_zero_eq_constantCoeff_apply]
  linarith

lemma g1 : coeff 1 F = 1 := by
  have h := congrArg (coeff 1) hFm
  simp only [map_add, map_sub, map_neg, map_zero, coeff_C_mul, coeff_mul_X_pow', coeff_mul_C,
    coeff_X_pow, coeff_C, coeff_derivative] at h
  norm_num [s0, s1, g0] at h
  linarith

lemma g2 : coeff 2 F = -2 := by
  have h := congrArg (coeff 2) hFm
  simp only [map_add, map_sub, map_neg, map_zero, coeff_C_mul, coeff_mul_X_pow', coeff_mul_C,
    coeff_X_pow, coeff_C, coeff_derivative] at h
  norm_num [s0, s1, s2, g0, g1] at h
  linarith

lemma g3 : coeff 3 F = 7 := by
  have h := congrArg (coeff 3) hFm
  simp only [map_add, map_sub, map_neg, map_zero, coeff_C_mul, coeff_mul_X_pow', coeff_mul_C,
    coeff_X_pow, coeff_C, coeff_derivative] at h
  norm_num [s0, s1, s2, s3, g0, g1, g2] at h
  linarith

lemma g4 : coeff 4 F = -26 := by
  have h := congrArg (coeff 4) hFm
  simp only [map_add, map_sub, map_neg, map_zero, coeff_C_mul, coeff_mul_X_pow', coeff_mul_C,
    coeff_X_pow, coeff_C, coeff_derivative] at h
  norm_num [s0, s1, s2, s3, s4, g0, g1, g2, g3] at h
  linarith

lemma g5 : coeff 5 F = 107 := by
  have h := congrArg (coeff 5) hFm
  simp only [map_add, map_sub, map_neg, map_zero, coeff_C_mul, coeff_mul_X_pow', coeff_mul_C,
    coeff_X_pow, coeff_C, coeff_derivative] at h
  norm_num [s0, s1, s2, s3, s4, s5, g0, g1, g2, g3, g4] at h
  linarith

lemma g6 : coeff 6 F = -468 := by
  have h := congrArg (coeff 6) hFm
  simp only [map_add, map_sub, map_neg, map_zero, coeff_C_mul, coeff_mul_X_pow', coeff_mul_C,
    coeff_X_pow, coeff_C, coeff_derivative] at h
  norm_num [s0, s1, s2, s3, s4, s5, s6, g0, g1, g2, g3, g4, g5] at h
  linarith

end OMA.P080244

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a080244.main) := by
  intro h
  have h6 := h 6 (by norm_num)
  norm_num [OMA.P080244.a_eq, OMA.P080244.g1, OMA.P080244.g2, OMA.P080244.g3, OMA.P080244.g4,
    OMA.P080244.g5, OMA.P080244.g6] at h6
