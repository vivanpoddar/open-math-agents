import OMAStatements.S_oeis_a026030
import Mathlib

namespace OMA.P026030

open PowerSeries OMA.S_oeis_a026030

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
noncomputable def F : PowerSeries ℚ := ((1 - 8 * X + 21 * X ^ 2 - 20 * X ^ 3 + 4 * X ^ 4) + (-1 + 6 * X - 11 * X ^ 2 + 6 * X ^ 3) * S) * (2 : PowerSeries ℚ)⁻¹

lemma hD0 : constantCoeff (2 : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hF : (2) * F = (1 - 8 * X + 21 * X ^ 2 - 20 * X ^ 3 + 4 * X ^ 4) + (-1 + 6 * X - 11 * X ^ 2 + 6 * X ^ 3) * S := by
  unfold F
  rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ hD0, mul_one]

lemma a_eq (j : ℕ) : a j = coeff (j + 5) F := by
  unfold a F
  congr 1
  try ring


lemma hconj : constantCoeff ((1 - 8 * X + 21 * X ^ 2 - 20 * X ^ 3 + 4 * X ^ 4) - (-1 + 6 * X - 11 * X ^ 2 + 6 * X ^ 3) * S : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hFX : F = X ^ 5 * ((4 * X - 16 * X ^ 2 + 16 * X ^ 3) * ((1 - 8 * X + 21 * X ^ 2 - 20 * X ^ 3 + 4 * X ^ 4) - (-1 + 6 * X - 11 * X ^ 2 + 6 * X ^ 3) * S : PowerSeries ℚ)⁻¹ * (2 : PowerSeries ℚ)⁻¹) := by
  have h1 := PowerSeries.mul_inv_cancel _ hconj
  have h2 := hS
  unfold F
  unfold R at h2
  have key : ((1 - 8 * X + 21 * X ^ 2 - 20 * X ^ 3 + 4 * X ^ 4) + (-1 + 6 * X - 11 * X ^ 2 + 6 * X ^ 3) * S) = X ^ 5 * ((4 * X - 16 * X ^ 2 + 16 * X ^ 3) * ((1 - 8 * X + 21 * X ^ 2 - 20 * X ^ 3 + 4 * X ^ 4) - (-1 + 6 * X - 11 * X ^ 2 + 6 * X ^ 3) * S : PowerSeries ℚ)⁻¹) := by
    linear_combination (-((1 - 8 * X + 21 * X ^ 2 - 20 * X ^ 3 + 4 * X ^ 4) + (-1 + 6 * X - 11 * X ^ 2 + 6 * X ^ 3) * S)) * h1
      + (-((-1 + 6 * X - 11 * X ^ 2 + 6 * X ^ 3 : PowerSeries ℚ) ^ 2) * ((1 - 8 * X + 21 * X ^ 2 - 20 * X ^ 3 + 4 * X ^ 4) - (-1 + 6 * X - 11 * X ^ 2 + 6 * X ^ 3) * S : PowerSeries ℚ)⁻¹) * h2
  rw [key]
  ring

lemma hGF : X ^ 5 * G = F := by
  ext j
  rw [hFX, coeff_X_pow_mul', coeff_X_pow_mul']
  by_cases hj : 5 ≤ j
  · rw [if_pos hj, if_pos hj, G, coeff_mk, a_eq, hFX]
    have e : j - 5 + 5 = j := by omega
    rw [e, coeff_X_pow_mul', if_pos hj]
  · rw [if_neg hj, if_neg hj]

lemma hG : X ^ 5 * (2) * G = (1 - 8 * X + 21 * X ^ 2 - 20 * X ^ 3 + 4 * X ^ 4) + (-1 + 6 * X - 11 * X ^ 2 + 6 * X ^ 3) * S := by
  have e : X ^ 5 * (2) * G = (2) * (X ^ 5 * G) := by ring
  rw [e, hGF]
  exact hF

lemma dP : derivative ℚ (1 - 8 * X + 21 * X ^ 2 - 20 * X ^ 3 + 4 * X ^ 4 : PowerSeries ℚ) = -8 + 42 * X - 60 * X ^ 2 + 16 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dQ : derivative ℚ (-1 + 6 * X - 11 * X ^ 2 + 6 * X ^ 3 : PowerSeries ℚ) = 6 - 22 * X + 18 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dDl : derivative ℚ (1 - 4 * X : PowerSeries ℚ) = -4 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dD : derivative ℚ (X ^ 5 * (2) : PowerSeries ℚ) = 10 * X ^ 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring


lemma hODE : (-4 * X ^ 5 + 40 * X ^ 6 - 140 * X ^ 7 + 200 * X ^ 8 - 96 * X ^ 9) * derivative ℚ G + (-20 * X ^ 4 + 168 * X ^ 5 - 468 * X ^ 6 + 488 * X ^ 7 - 144 * X ^ 8) * G = -24 * X ^ 5 + 96 * X ^ 6 - 96 * X ^ 7 := by
  have h := ode S R (X ^ 5 * (2)) (1 - 8 * X + 21 * X ^ 2 - 20 * X ^ 3 + 4 * X ^ 4) (-1 + 6 * X - 11 * X ^ 2 + 6 * X ^ 3) G hS hG
  rw [dP, dQ, dD] at h
  unfold R at h
  rw [dDl] at h
  linear_combination h

lemma hu : (-4 + 40 * X - 140 * X ^ 2 + 200 * X ^ 3 - 96 * X ^ 4 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma hT : (X - 10 * X ^ 2 + 35 * X ^ 3 - 50 * X ^ 4 + 24 * X ^ 5) * derivative ℚ G + (5 - 42 * X + 117 * X ^ 2 - 122 * X ^ 3 + 36 * X ^ 4) * G - (6 * X - 24 * X ^ 2 + 24 * X ^ 3) = 0 := by
  have h := hODE
  have hc : (X ^ 5 * (-4 + 40 * X - 140 * X ^ 2 + 200 * X ^ 3 - 96 * X ^ 4) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu
  have hm : (X ^ 5 * (-4 + 40 * X - 140 * X ^ 2 + 200 * X ^ 3 - 96 * X ^ 4)) * ((X - 10 * X ^ 2 + 35 * X ^ 3 - 50 * X ^ 4 + 24 * X ^ 5) * derivative ℚ G + (5 - 42 * X + 117 * X ^ 2 - 122 * X ^ 3 + 36 * X ^ 4) * G - (6 * X - 24 * X ^ 2 + 24 * X ^ 3)) = 0 := by
    linear_combination (X - 10 * X ^ 2 + 35 * X ^ 3 - 50 * X ^ 4 + 24 * X ^ 5) * h
  exact (mul_eq_zero.mp hm).resolve_left hc


lemma hTC : C (1 : ℚ) * (X ^ 1 * derivative ℚ G) + C (-10 : ℚ) * (X ^ 2 * derivative ℚ G)
      + C (35 : ℚ) * (X ^ 3 * derivative ℚ G) + C (-50 : ℚ) * (X ^ 4 * derivative ℚ G)
      + C (24 : ℚ) * (X ^ 5 * derivative ℚ G) + C (5 : ℚ) * G
      + C (-42 : ℚ) * (X ^ 1 * G) + C (117 : ℚ) * (X ^ 2 * G)
      + C (-122 : ℚ) * (X ^ 3 * G) + C (36 : ℚ) * (X ^ 4 * G)
      - (C (6 : ℚ) * X ^ 1 + C (-24 : ℚ) * X ^ 2 + C (24 : ℚ) * X ^ 3) = 0 := by
  have h := hT
  simp only [map_ofNat, map_neg, map_one]
  linear_combination h


lemma hrec (N : ℕ) :
    (((N : ℚ) + 5) + 5) * a (N + 5) + (-10 * ((N : ℚ) + 5) - 32) * a (N + 4)
      + (35 * ((N : ℚ) + 5) + 47) * a (N + 3) + (-50 * ((N : ℚ) + 5) + 28) * a (N + 2)
      + (24 * ((N : ℚ) + 5) - 60) * a (N + 1) = 0 := by
  have h := congrArg (coeff (N + 5)) hTC
  have e0 : coeff (N + 5) (X ^ 1 * derivative ℚ G) = a (N + 5) * ((N : ℚ) + 5) := by
    rw [show N + 5 = N + 4 + 1 from rfl, coeff_X_pow_mul, coeff_derivative, G, coeff_mk]
    push_cast
    ring
  have e1 : coeff (N + 5) (X ^ 2 * derivative ℚ G) = a (N + 4) * ((N : ℚ) + 4) := by
    rw [show N + 5 = N + 3 + 2 from rfl, coeff_X_pow_mul, coeff_derivative, G, coeff_mk]
    push_cast
    ring
  have e2 : coeff (N + 5) (X ^ 3 * derivative ℚ G) = a (N + 3) * ((N : ℚ) + 3) := by
    rw [show N + 5 = N + 2 + 3 from rfl, coeff_X_pow_mul, coeff_derivative, G, coeff_mk]
    push_cast
    ring
  have e3 : coeff (N + 5) (X ^ 4 * derivative ℚ G) = a (N + 2) * ((N : ℚ) + 2) := by
    rw [show N + 5 = N + 1 + 4 from rfl, coeff_X_pow_mul, coeff_derivative, G, coeff_mk]
    push_cast
    ring
  have e4 : coeff (N + 5) (X ^ 5 * derivative ℚ G) = a (N + 1) * ((N : ℚ) + 1) := by
    rw [show N + 5 = N + 0 + 5 from rfl, coeff_X_pow_mul, coeff_derivative, G, coeff_mk]
    push_cast
    ring
  have f0 : coeff (N + 5) G = a (N + 5) := by
    rw [G, coeff_mk]
  have f1 : coeff (N + 5) (X ^ 1 * G) = a (N + 4) := by
    rw [show N + 5 = N + 4 + 1 from rfl, coeff_X_pow_mul, G, coeff_mk]
  have f2 : coeff (N + 5) (X ^ 2 * G) = a (N + 3) := by
    rw [show N + 5 = N + 3 + 2 from rfl, coeff_X_pow_mul, G, coeff_mk]
  have f3 : coeff (N + 5) (X ^ 3 * G) = a (N + 2) := by
    rw [show N + 5 = N + 2 + 3 from rfl, coeff_X_pow_mul, G, coeff_mk]
  have f4 : coeff (N + 5) (X ^ 4 * G) = a (N + 1) := by
    rw [show N + 5 = N + 1 + 4 from rfl, coeff_X_pow_mul, G, coeff_mk]
  have s1 : coeff (N + 5) (X ^ 1 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s2 : coeff (N + 5) (X ^ 2 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s3 : coeff (N + 5) (X ^ 3 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [LinearMap.map_add, LinearMap.map_sub, coeff_C_mul, e0, e1, e2, e3, e4, f0, f1, f2, f3, f4, s1, s2, s3, LinearMap.map_zero,
    mul_zero, sub_zero, add_zero] at h
  linear_combination h

end OMA.P026030

theorem OMA.solution : type_of% @OMA.S_oeis_a026030.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 5 := ⟨n - 5, by omega⟩
  have h := OMA.P026030.hrec N
  have t1 : N + 5 - 1 = N + 4 := by omega
  have t2 : N + 5 - 2 = N + 3 := by omega
  have t3 : N + 5 - 3 = N + 2 := by omega
  have t4 : N + 5 - 4 = N + 1 := by omega
  simp only [t1, t2, t3, t4]
  push_cast
  linear_combination h
