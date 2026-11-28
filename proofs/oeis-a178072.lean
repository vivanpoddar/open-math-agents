import OMAStatements.S_oeis_a178072
import Mathlib

namespace OMA.P178072

open PowerSeries OMA.S_oeis_a178072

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
noncomputable def F : PowerSeries ℚ := ((1 + 2 * X + X ^ 2) + (-1) * S) * (4 + 2 * X ^ 2 : PowerSeries ℚ)⁻¹

lemma hD0 : constantCoeff (4 + 2 * X ^ 2 : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hF : (4 + 2 * X ^ 2) * F = (1 + 2 * X + X ^ 2) + (-1) * S := by
  unfold F
  rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ hD0, mul_one]

lemma a_eq (j : ℕ) : a j = coeff (j + 1) F := by
  unfold a F
  congr 1
  try ring


lemma hconj : constantCoeff ((1 + 2 * X + X ^ 2) - (-1) * S : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hFX : F = X ^ 1 * ((8 + 4 * X ^ 2) * ((1 + 2 * X + X ^ 2) - (-1) * S : PowerSeries ℚ)⁻¹ * (4 + 2 * X ^ 2 : PowerSeries ℚ)⁻¹) := by
  have h1 := PowerSeries.mul_inv_cancel _ hconj
  have h2 := hS
  unfold F
  unfold R at h2
  have key : ((1 + 2 * X + X ^ 2) + (-1) * S) = X ^ 1 * ((8 + 4 * X ^ 2) * ((1 + 2 * X + X ^ 2) - (-1) * S : PowerSeries ℚ)⁻¹) := by
    linear_combination (-((1 + 2 * X + X ^ 2) + (-1) * S)) * h1
      + (-((-1 : PowerSeries ℚ) ^ 2) * ((1 + 2 * X + X ^ 2) - (-1) * S : PowerSeries ℚ)⁻¹) * h2
  rw [key]
  ring

lemma hGF : X ^ 1 * G = F := by
  ext j
  rw [hFX, coeff_X_pow_mul', coeff_X_pow_mul']
  by_cases hj : 1 ≤ j
  · rw [if_pos hj, if_pos hj, G, coeff_mk, a_eq, hFX]
    have e : j - 1 + 1 = j := by omega
    rw [e, coeff_X_pow_mul', if_pos hj]
  · rw [if_neg hj, if_neg hj]

lemma hG : X ^ 1 * (4 + 2 * X ^ 2) * G = (1 + 2 * X + X ^ 2) + (-1) * S := by
  have e : X ^ 1 * (4 + 2 * X ^ 2) * G = (4 + 2 * X ^ 2) * (X ^ 1 * G) := by ring
  rw [e, hGF]
  exact hF

lemma dP : derivative ℚ (1 + 2 * X + X ^ 2 : PowerSeries ℚ) = 2 + 2 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dQ : derivative ℚ (-1 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dDl : derivative ℚ (1 - 4 * X + 6 * X ^ 2 + X ^ 4 : PowerSeries ℚ) = -4 + 12 * X + 4 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dD : derivative ℚ (X ^ 1 * (4 + 2 * X ^ 2) : PowerSeries ℚ) = 4 + 6 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring


lemma hE0 : (-8 * X + 32 * X ^ 2 - 52 * X ^ 3 + 16 * X ^ 4 - 32 * X ^ 5 - 4 * X ^ 7) * derivative ℚ G + (-8 + 16 * X - 12 * X ^ 2 + 40 * X ^ 3 - 40 * X ^ 4 - 4 * X ^ 6) * G = -8 + 16 * X + 12 * X ^ 2 - 8 * X ^ 3 + 4 * X ^ 4 := by
  have h := ode S R (X ^ 1 * (4 + 2 * X ^ 2)) (1 + 2 * X + X ^ 2) (-1) G hS hG
  rw [dP, dQ, dD] at h
  unfold R at h
  rw [dDl] at h
  linear_combination h

lemma hE1 : (-8 * X + 32 * X ^ 2 - 52 * X ^ 3 + 16 * X ^ 4 - 32 * X ^ 5 - 4 * X ^ 7) * derivative ℚ (derivative ℚ G) + (-16 + 80 * X - 168 * X ^ 2 + 104 * X ^ 3 - 200 * X ^ 4 - 32 * X ^ 6) * derivative ℚ G + (16 - 24 * X + 120 * X ^ 2 - 160 * X ^ 3 - 24 * X ^ 5) * G
    = 16 + 24 * X - 24 * X ^ 2 + 16 * X ^ 3 := by
  have h := congrArg (derivative ℚ) hE0
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero] at h
  push_cast at h
  linear_combination h


lemma hu : (-8 + 32 * X - 52 * X ^ 2 + 16 * X ^ 3 - 32 * X ^ 4 - 4 * X ^ 6 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma hT : (2 * X ^ 2 + 2 * X ^ 3 - 27 * X ^ 4 + 61 * X ^ 5 - 12 * X ^ 6 + 40 * X ^ 7 + X ^ 8 + 5 * X ^ 9) * derivative ℚ (derivative ℚ G) + (4 * X + 8 * X ^ 2 - 90 * X ^ 3 + 236 * X ^ 4 - 96 * X ^ 5 + 282 * X ^ 6 + 8 * X ^ 7 + 44 * X ^ 8) * derivative ℚ G + (4 * X - 30 * X ^ 2 + 12 * X ^ 3 - 150 * X ^ 4 + 240 * X ^ 5 + 6 * X ^ 6 + 34 * X ^ 7) * G - (4 * X - 42 * X ^ 2 - 36 * X ^ 3 + 34 * X ^ 4 - 24 * X ^ 5) = 0 := by
  have hc : (X ^ 1 * (-8 + 32 * X - 52 * X ^ 2 + 16 * X ^ 3 - 32 * X ^ 4 - 4 * X ^ 6) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu
  have hm : (X ^ 1 * (-8 + 32 * X - 52 * X ^ 2 + 16 * X ^ 3 - 32 * X ^ 4 - 4 * X ^ 6)) ^ 2 * ((2 * X ^ 2 + 2 * X ^ 3 - 27 * X ^ 4 + 61 * X ^ 5 - 12 * X ^ 6 + 40 * X ^ 7 + X ^ 8 + 5 * X ^ 9) * derivative ℚ (derivative ℚ G) + (4 * X + 8 * X ^ 2 - 90 * X ^ 3 + 236 * X ^ 4 - 96 * X ^ 5 + 282 * X ^ 6 + 8 * X ^ 7 + 44 * X ^ 8) * derivative ℚ G + (4 * X - 30 * X ^ 2 + 12 * X ^ 3 - 150 * X ^ 4 + 240 * X ^ 5 + 6 * X ^ 6 + 34 * X ^ 7) * G - (4 * X - 42 * X ^ 2 - 36 * X ^ 3 + 34 * X ^ 4 - 24 * X ^ 5)) = 0 := by
    linear_combination (-64 * X ^ 3 + 512 * X ^ 4 - 1856 * X ^ 5 + 3584 * X ^ 6 - 4240 * X ^ 7 + 3712 * X ^ 8 - 3648 * X ^ 9 + 1280 * X ^ 10 - 1440 * X ^ 11 + 128 * X ^ 12 - 256 * X ^ 13 - 16 * X ^ 15) * hE0 + (-16 * X ^ 3 + 48 * X ^ 4 + 176 * X ^ 5 - 1424 * X ^ 6 + 3420 * X ^ 7 - 4372 * X ^ 8 + 3728 * X ^ 9 - 4240 * X ^ 10 + 1240 * X ^ 11 - 1768 * X ^ 12 + 96 * X ^ 13 - 320 * X ^ 14 - 4 * X ^ 15 - 20 * X ^ 16) * hE1
  exact (mul_eq_zero.mp hm).resolve_left (pow_ne_zero _ hc)

/-- Iterated derivative. -/
noncomputable def dn : ℕ → PowerSeries ℚ → PowerSeries ℚ
  | 0, f => f
  | (j + 1), f => dn j (derivative ℚ f)

lemma coeff_dn (j : ℕ) : ∀ (m : ℕ) (f : PowerSeries ℚ),
    coeff m (dn j f) = coeff (m + j) f * ((m + j).descFactorial j : ℚ) := by
  induction j with
  | zero =>
    intro m f
    simp [dn]
  | succ j ih =>
    intro m f
    rw [dn, ih, coeff_derivative, show m + (j + 1) = m + j + 1 from rfl, Nat.succ_descFactorial_succ]
    push_cast
    ring

lemma coeff_term (b : ℕ → ℚ) (i j e t : ℕ) (he : e = i + j) (hi : i ≤ t) :
    coeff t (X ^ e * dn j (PowerSeries.mk b)) = b (t - i) * ((t - i).descFactorial j : ℚ) := by
  subst he
  rw [coeff_X_pow_mul']
  by_cases h : i + j ≤ t
  · rw [if_pos h, coeff_dn, coeff_mk]
    have e1 : t - (i + j) + j = t - i := by omega
    rw [e1]
  · rw [if_neg h]
    have hz : (t - i).descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [hz]
    simp

lemma df1 (t : ℕ) : (t.descFactorial 1 : ℚ) = t := by
  simp

lemma df2 (t : ℕ) : (t.descFactorial 2 : ℚ) = t * ((t : ℚ) - 1) := by
  rcases t with _ | t
  · simp
  · rw [Nat.succ_descFactorial_succ, Nat.descFactorial_one]
    push_cast
    ring

lemma df3 (t : ℕ) : (t.descFactorial 3 : ℚ) = t * ((t : ℚ) - 1) * ((t : ℚ) - 2) := by
  rcases t with _ | _ | t
  · simp
  · simp [Nat.descFactorial]
  · rw [Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ, Nat.descFactorial_one]
    push_cast
    ring

lemma dn0 : dn 0 (PowerSeries.mk a) = G := rfl

lemma dn1 : dn 1 (PowerSeries.mk a) = derivative ℚ G := rfl

lemma dn2 : dn 2 (PowerSeries.mk a) = derivative ℚ (derivative ℚ G) := rfl

lemma dn3 : dn 3 (PowerSeries.mk a) = derivative ℚ (derivative ℚ (derivative ℚ G)) := rfl


lemma hTC : C (2 : ℚ) * (X ^ 2 * dn 2 (PowerSeries.mk a))
      + C (2 : ℚ) * (X ^ 3 * dn 2 (PowerSeries.mk a))
      + C (-27 : ℚ) * (X ^ 4 * dn 2 (PowerSeries.mk a))
      + C (61 : ℚ) * (X ^ 5 * dn 2 (PowerSeries.mk a))
      + C (-12 : ℚ) * (X ^ 6 * dn 2 (PowerSeries.mk a))
      + C (40 : ℚ) * (X ^ 7 * dn 2 (PowerSeries.mk a))
      + C (1 : ℚ) * (X ^ 8 * dn 2 (PowerSeries.mk a))
      + C (5 : ℚ) * (X ^ 9 * dn 2 (PowerSeries.mk a))
      + C (4 : ℚ) * (X ^ 1 * dn 1 (PowerSeries.mk a))
      + C (8 : ℚ) * (X ^ 2 * dn 1 (PowerSeries.mk a))
      + C (-90 : ℚ) * (X ^ 3 * dn 1 (PowerSeries.mk a))
      + C (236 : ℚ) * (X ^ 4 * dn 1 (PowerSeries.mk a))
      + C (-96 : ℚ) * (X ^ 5 * dn 1 (PowerSeries.mk a))
      + C (282 : ℚ) * (X ^ 6 * dn 1 (PowerSeries.mk a))
      + C (8 : ℚ) * (X ^ 7 * dn 1 (PowerSeries.mk a))
      + C (44 : ℚ) * (X ^ 8 * dn 1 (PowerSeries.mk a))
      + C (4 : ℚ) * (X ^ 1 * dn 0 (PowerSeries.mk a))
      + C (-30 : ℚ) * (X ^ 2 * dn 0 (PowerSeries.mk a))
      + C (12 : ℚ) * (X ^ 3 * dn 0 (PowerSeries.mk a))
      + C (-150 : ℚ) * (X ^ 4 * dn 0 (PowerSeries.mk a))
      + C (240 : ℚ) * (X ^ 5 * dn 0 (PowerSeries.mk a))
      + C (6 : ℚ) * (X ^ 6 * dn 0 (PowerSeries.mk a))
      + C (34 : ℚ) * (X ^ 7 * dn 0 (PowerSeries.mk a))
      - (C (4 : ℚ) * X ^ 1 + C (-42 : ℚ) * X ^ 2 + C (-36 : ℚ) * X ^ 3 + C (34 : ℚ) * X ^ 4
        + C (-24 : ℚ) * X ^ 5) = 0 := by
  have h := hT
  simp only [dn0, dn1, dn2, dn3]
  simp only [map_ofNat, map_neg, map_one]
  linear_combination h


lemma hrec (N : ℕ) :
    (2 * ((N : ℚ) + 7) ^ 2 + 2 * ((N : ℚ) + 7)) * a (N + 7)
      + (2 * ((N : ℚ) + 7) ^ 2 + 2 * ((N : ℚ) + 7)) * a (N + 6)
      + (-27 * ((N : ℚ) + 7) ^ 2 + 45 * ((N : ℚ) + 7) - 12) * a (N + 5)
      + (61 * ((N : ℚ) + 7) ^ 2 - 191 * ((N : ℚ) + 7) + 36) * a (N + 4)
      + (-12 * ((N : ℚ) + 7) ^ 2 + 12 * ((N : ℚ) + 7) - 6) * a (N + 3)
      + (40 * ((N : ℚ) + 7) ^ 2 - 158 * ((N : ℚ) + 7) + 30) * a (N + 2)
      + (((N : ℚ) + 7) ^ 2 - 5 * ((N : ℚ) + 7)) * a (N + 1)
      + (5 * ((N : ℚ) + 7) ^ 2 - 31 * ((N : ℚ) + 7) + 6) * a N = 0 := by
  have h := congrArg (coeff (N + 7)) hTC
  have e0_2 := coeff_term a 0 2 2 (N + 7) rfl (by omega)
  have e1_2 := coeff_term a 1 2 3 (N + 7) rfl (by omega)
  have e2_2 := coeff_term a 2 2 4 (N + 7) rfl (by omega)
  have e3_2 := coeff_term a 3 2 5 (N + 7) rfl (by omega)
  have e4_2 := coeff_term a 4 2 6 (N + 7) rfl (by omega)
  have e5_2 := coeff_term a 5 2 7 (N + 7) rfl (by omega)
  have e6_2 := coeff_term a 6 2 8 (N + 7) rfl (by omega)
  have e7_2 := coeff_term a 7 2 9 (N + 7) rfl (by omega)
  have e0_1 := coeff_term a 0 1 1 (N + 7) rfl (by omega)
  have e1_1 := coeff_term a 1 1 2 (N + 7) rfl (by omega)
  have e2_1 := coeff_term a 2 1 3 (N + 7) rfl (by omega)
  have e3_1 := coeff_term a 3 1 4 (N + 7) rfl (by omega)
  have e4_1 := coeff_term a 4 1 5 (N + 7) rfl (by omega)
  have e5_1 := coeff_term a 5 1 6 (N + 7) rfl (by omega)
  have e6_1 := coeff_term a 6 1 7 (N + 7) rfl (by omega)
  have e7_1 := coeff_term a 7 1 8 (N + 7) rfl (by omega)
  have e1_0 := coeff_term a 1 0 1 (N + 7) rfl (by omega)
  have e2_0 := coeff_term a 2 0 2 (N + 7) rfl (by omega)
  have e3_0 := coeff_term a 3 0 3 (N + 7) rfl (by omega)
  have e4_0 := coeff_term a 4 0 4 (N + 7) rfl (by omega)
  have e5_0 := coeff_term a 5 0 5 (N + 7) rfl (by omega)
  have e6_0 := coeff_term a 6 0 6 (N + 7) rfl (by omega)
  have e7_0 := coeff_term a 7 0 7 (N + 7) rfl (by omega)
  have s1 : coeff (N + 7) (X ^ 1 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s2 : coeff (N + 7) (X ^ 2 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s3 : coeff (N + 7) (X ^ 3 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s4 : coeff (N + 7) (X ^ 4 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s5 : coeff (N + 7) (X ^ 5 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have t1 : N + 7 - 1 = N + 6 := by omega
  have t2 : N + 7 - 2 = N + 5 := by omega
  have t3 : N + 7 - 3 = N + 4 := by omega
  have t4 : N + 7 - 4 = N + 3 := by omega
  have t5 : N + 7 - 5 = N + 2 := by omega
  have t6 : N + 7 - 6 = N + 1 := by omega
  have t7 : N + 7 - 7 = N := by omega
  simp only [LinearMap.map_add, LinearMap.map_sub, coeff_C_mul, e0_2, e1_2, e2_2, e3_2, e4_2, e5_2, e6_2, e7_2, e0_1, e1_1, e2_1, e3_1, e4_1, e5_1, e6_1, e7_1, e1_0, e2_0, e3_0, e4_0, e5_0, e6_0, e7_0, s1, s2, s3, s4, s5, LinearMap.map_zero,
    mul_zero, sub_zero, add_zero] at h
  simp only [t1, t2, t3, t4, t5, t6, t7, Nat.sub_zero, df1, df2, df3, Nat.descFactorial_zero, Nat.cast_one,
    mul_one] at h
  push_cast at h
  linear_combination h

end OMA.P178072

theorem OMA.solution : type_of% @OMA.S_oeis_a178072.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 7 := ⟨n - 7, by omega⟩
  have h := OMA.P178072.hrec N
  have t1 : N + 7 - 1 = N + 6 := by omega
  have t2 : N + 7 - 2 = N + 5 := by omega
  have t3 : N + 7 - 3 = N + 4 := by omega
  have t4 : N + 7 - 4 = N + 3 := by omega
  have t5 : N + 7 - 5 = N + 2 := by omega
  have t6 : N + 7 - 6 = N + 1 := by omega
  have t7 : N + 7 - 7 = N := by omega
  simp only [t1, t2, t3, t4, t5, t6, t7]
  push_cast
  linear_combination h
