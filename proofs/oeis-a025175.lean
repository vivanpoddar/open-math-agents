import OMAStatements.S_oeis_a025175
import Mathlib

namespace OMA.P025175

open PowerSeries OMA.S_oeis_a025175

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

/-- The first-order differential equation satisfied by a series of the form (P + Q sqrt(Δ)) / D. -/
lemma ode (S Δ D P Q G : PowerSeries ℚ) (hS : S ^ 2 = Δ) (hG : D * G = P + Q * S) :
    2 * Δ * Q * D * derivative ℚ G
      + (2 * Δ * Q * derivative ℚ D - (2 * Δ * derivative ℚ Q + Q * derivative ℚ Δ) * D) * G
    = 2 * Δ * Q * derivative ℚ P - (2 * Δ * derivative ℚ Q + Q * derivative ℚ Δ) * P := by
  have hS' := congrArg (derivative ℚ) hS
  have hG' := congrArg (derivative ℚ) hG
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at hS' hG'
  push_cast at hS' hG'
  linear_combination (2 * Δ * Q) * hG' - (2 * Δ * derivative ℚ Q + Q * derivative ℚ Δ) * hG
    + (Q ^ 2 * S) * hS' - (2 * Q ^ 2 * derivative ℚ S) * hS

lemma dOfNat (m : ℕ) [m.AtLeastTwo] : derivative ℚ (ofNat(m) : PowerSeries ℚ) = 0 := by
  rw [← Nat.cast_ofNat (R := PowerSeries ℚ)]
  exact Derivation.map_natCast _ _

noncomputable def G : PowerSeries ℚ := PowerSeries.mk a

/-- The series whose coefficients define the sequence. -/
noncomputable def F : PowerSeries ℚ := ((1 - 4 * X + 16 * X ^ 2) + (-1 + 2 * X) * S) * (6 - 24 * X + 96 * X ^ 2 : PowerSeries ℚ)⁻¹

lemma hD0 : constantCoeff (6 - 24 * X + 96 * X ^ 2 : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hF : (6 - 24 * X + 96 * X ^ 2) * F = (1 - 4 * X + 16 * X ^ 2) + (-1 + 2 * X) * S := by
  unfold F
  rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ hD0, mul_one]

lemma a_eq (j : ℕ) : a j = coeff (j + 2) F := by
  unfold a F
  congr 1
  try ring


lemma hconj : constantCoeff ((1 - 4 * X + 16 * X ^ 2) - (-1 + 2 * X) * S : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hFX : F = X ^ 2 * ((12 - 48 * X + 192 * X ^ 2) * ((1 - 4 * X + 16 * X ^ 2) - (-1 + 2 * X) * S : PowerSeries ℚ)⁻¹ * (6 - 24 * X + 96 * X ^ 2 : PowerSeries ℚ)⁻¹) := by
  have h1 := PowerSeries.mul_inv_cancel _ hconj
  have h2 := hS
  unfold F
  unfold R at h2
  have key : ((1 - 4 * X + 16 * X ^ 2) + (-1 + 2 * X) * S) = X ^ 2 * ((12 - 48 * X + 192 * X ^ 2) * ((1 - 4 * X + 16 * X ^ 2) - (-1 + 2 * X) * S : PowerSeries ℚ)⁻¹) := by
    linear_combination (-((1 - 4 * X + 16 * X ^ 2) + (-1 + 2 * X) * S)) * h1
      + (-((-1 + 2 * X : PowerSeries ℚ) ^ 2) * ((1 - 4 * X + 16 * X ^ 2) - (-1 + 2 * X) * S : PowerSeries ℚ)⁻¹) * h2
  rw [key]
  ring

lemma hGF : X ^ 2 * G = F := by
  ext j
  rw [hFX, coeff_X_pow_mul', coeff_X_pow_mul']
  by_cases hj : 2 ≤ j
  · rw [if_pos hj, if_pos hj, G, coeff_mk, a_eq, hFX]
    have e : j - 2 + 2 = j := by omega
    rw [e, coeff_X_pow_mul', if_pos hj]
  · rw [if_neg hj, if_neg hj]

lemma hG : X ^ 2 * (6 - 24 * X + 96 * X ^ 2) * G = (1 - 4 * X + 16 * X ^ 2) + (-1 + 2 * X) * S := by
  have e : X ^ 2 * (6 - 24 * X + 96 * X ^ 2) * G = (6 - 24 * X + 96 * X ^ 2) * (X ^ 2 * G) := by ring
  rw [e, hGF]
  exact hF

lemma dP : derivative ℚ (1 - 4 * X + 16 * X ^ 2 : PowerSeries ℚ) = -4 + 32 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dQ : derivative ℚ (-1 + 2 * X : PowerSeries ℚ) = 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dDl : derivative ℚ (1 - 4 * X + 16 * X ^ 2 : PowerSeries ℚ) = -4 + 32 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dD : derivative ℚ (X ^ 2 * (6 - 24 * X + 96 * X ^ 2) : PowerSeries ℚ) = 12 * X - 72 * X ^ 2 + 384 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring


lemma hODE : (-12 * X ^ 2 + 120 * X ^ 3 - 768 * X ^ 4 + 2688 * X ^ 5 - 6144 * X ^ 6 + 6144 * X ^ 7) * derivative ℚ G + (-24 * X + 240 * X ^ 2 - 1680 * X ^ 3 + 5952 * X ^ 4 - 14592 * X ^ 5 + 12288 * X ^ 6) * G = -24 * X + 96 * X ^ 2 - 384 * X ^ 3 := by
  have h := ode S R (X ^ 2 * (6 - 24 * X + 96 * X ^ 2)) (1 - 4 * X + 16 * X ^ 2) (-1 + 2 * X) G hS hG
  rw [dP, dQ, dD] at h
  unfold R at h
  rw [dDl] at h
  linear_combination h

lemma hu : (-12 + 120 * X - 768 * X ^ 2 + 2688 * X ^ 3 - 6144 * X ^ 4 + 6144 * X ^ 5 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma hT : (X - 6 * X ^ 2 + 24 * X ^ 3 - 32 * X ^ 4) * derivative ℚ G + (2 - 12 * X + 60 * X ^ 2 - 64 * X ^ 3) * G - (2) = 0 := by
  have h := hODE
  have hc : (X ^ 2 * (-12 + 120 * X - 768 * X ^ 2 + 2688 * X ^ 3 - 6144 * X ^ 4 + 6144 * X ^ 5) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu
  have hm : (X ^ 2 * (-12 + 120 * X - 768 * X ^ 2 + 2688 * X ^ 3 - 6144 * X ^ 4 + 6144 * X ^ 5)) * ((X - 6 * X ^ 2 + 24 * X ^ 3 - 32 * X ^ 4) * derivative ℚ G + (2 - 12 * X + 60 * X ^ 2 - 64 * X ^ 3) * G - (2)) = 0 := by
    linear_combination (X - 6 * X ^ 2 + 24 * X ^ 3 - 32 * X ^ 4) * h
  exact (mul_eq_zero.mp hm).resolve_left hc


lemma hTC : C (1 : ℚ) * (X ^ 1 * derivative ℚ G) + C (-6 : ℚ) * (X ^ 2 * derivative ℚ G)
      + C (24 : ℚ) * (X ^ 3 * derivative ℚ G) + C (-32 : ℚ) * (X ^ 4 * derivative ℚ G)
      + C (2 : ℚ) * G + C (-12 : ℚ) * (X ^ 1 * G) + C (60 : ℚ) * (X ^ 2 * G)
      + C (-64 : ℚ) * (X ^ 3 * G)
      - (C (2 : ℚ) * X ^ 0) = 0 := by
  have h := hT
  simp only [map_ofNat, map_neg, map_one]
  linear_combination h


lemma hrec (N : ℕ) :
    (((N : ℚ) + 3) + 2) * a (N + 3) + (-6 * ((N : ℚ) + 3) - 6) * a (N + 2)
      + (24 * ((N : ℚ) + 3) + 12) * a (N + 1) + (-32 * ((N : ℚ) + 3) + 32) * a N = 0 := by
  have h := congrArg (coeff (N + 3)) hTC
  have e0 : coeff (N + 3) (X ^ 1 * derivative ℚ G) = a (N + 3) * ((N : ℚ) + 3) := by
    rw [show N + 3 = N + 2 + 1 from rfl, coeff_X_pow_mul, coeff_derivative, G, coeff_mk]
    push_cast
    ring
  have e1 : coeff (N + 3) (X ^ 2 * derivative ℚ G) = a (N + 2) * ((N : ℚ) + 2) := by
    rw [show N + 3 = N + 1 + 2 from rfl, coeff_X_pow_mul, coeff_derivative, G, coeff_mk]
    push_cast
    ring
  have e2 : coeff (N + 3) (X ^ 3 * derivative ℚ G) = a (N + 1) * ((N : ℚ) + 1) := by
    rw [show N + 3 = N + 0 + 3 from rfl, coeff_X_pow_mul, coeff_derivative, G, coeff_mk]
    push_cast
    ring
  have e3 : coeff (N + 3) (X ^ 4 * derivative ℚ G) = a N * (N : ℚ) := by
    rcases N with _ | M
    · rw [coeff_X_pow_mul', if_neg (by omega)]
      simp
    · rw [show M + 1 + 3 = M + 4 from by omega, coeff_X_pow_mul, coeff_derivative, G, coeff_mk]
      push_cast
      ring
  have f0 : coeff (N + 3) G = a (N + 3) := by
    rw [G, coeff_mk]
  have f1 : coeff (N + 3) (X ^ 1 * G) = a (N + 2) := by
    rw [show N + 3 = N + 2 + 1 from rfl, coeff_X_pow_mul, G, coeff_mk]
  have f2 : coeff (N + 3) (X ^ 2 * G) = a (N + 1) := by
    rw [show N + 3 = N + 1 + 2 from rfl, coeff_X_pow_mul, G, coeff_mk]
  have f3 : coeff (N + 3) (X ^ 3 * G) = a N := by
    rw [coeff_X_pow_mul, G, coeff_mk]
  have s0 : coeff (N + 3) (X ^ 0 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [LinearMap.map_add, LinearMap.map_sub, coeff_C_mul, e0, e1, e2, e3, f0, f1, f2, f3, s0, LinearMap.map_zero,
    mul_zero, sub_zero, add_zero] at h
  linear_combination h

end OMA.P025175

theorem OMA.solution : type_of% @OMA.S_oeis_a025175.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 3 := ⟨n - 3, by omega⟩
  have h := OMA.P025175.hrec N
  have t1 : N + 3 - 1 = N + 2 := by omega
  have t2 : N + 3 - 2 = N + 1 := by omega
  have t3 : N + 3 - 3 = N := by omega
  simp only [t1, t2, t3]
  push_cast
  linear_combination h
