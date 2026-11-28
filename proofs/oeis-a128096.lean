import OMAStatements.S_oeis_a128096
import Mathlib

namespace OMA.P128096

open PowerSeries OMA.S_oeis_a128096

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
noncomputable def F : PowerSeries ℚ := ((2 - 5 * X + 2 * X ^ 2 - 3 * X ^ 3 + 2 * X ^ 4 - X ^ 5) + (-2 + 3 * X - X ^ 2 + X ^ 3) * S) * (2 : PowerSeries ℚ)⁻¹

lemma hD0 : constantCoeff (2 : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hF : (2) * F = (2 - 5 * X + 2 * X ^ 2 - 3 * X ^ 3 + 2 * X ^ 4 - X ^ 5) + (-2 + 3 * X - X ^ 2 + X ^ 3) * S := by
  unfold F
  rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ hD0, mul_one]

lemma a_eq (j : ℕ) : a j = coeff (j + 4) F := by
  unfold a F
  congr 1
  try ring


lemma hconj : constantCoeff ((2 - 5 * X + 2 * X ^ 2 - 3 * X ^ 3 + 2 * X ^ 4 - X ^ 5) - (-2 + 3 * X - X ^ 2 + X ^ 3) * S : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hFX : F = X ^ 4 * ((8 * X - 4 * X ^ 2 + 8 * X ^ 3) * ((2 - 5 * X + 2 * X ^ 2 - 3 * X ^ 3 + 2 * X ^ 4 - X ^ 5) - (-2 + 3 * X - X ^ 2 + X ^ 3) * S : PowerSeries ℚ)⁻¹ * (2 : PowerSeries ℚ)⁻¹) := by
  have h1 := PowerSeries.mul_inv_cancel _ hconj
  have h2 := hS
  unfold F
  unfold R at h2
  have key : ((2 - 5 * X + 2 * X ^ 2 - 3 * X ^ 3 + 2 * X ^ 4 - X ^ 5) + (-2 + 3 * X - X ^ 2 + X ^ 3) * S) = X ^ 4 * ((8 * X - 4 * X ^ 2 + 8 * X ^ 3) * ((2 - 5 * X + 2 * X ^ 2 - 3 * X ^ 3 + 2 * X ^ 4 - X ^ 5) - (-2 + 3 * X - X ^ 2 + X ^ 3) * S : PowerSeries ℚ)⁻¹) := by
    linear_combination (-((2 - 5 * X + 2 * X ^ 2 - 3 * X ^ 3 + 2 * X ^ 4 - X ^ 5) + (-2 + 3 * X - X ^ 2 + X ^ 3) * S)) * h1
      + (-((-2 + 3 * X - X ^ 2 + X ^ 3 : PowerSeries ℚ) ^ 2) * ((2 - 5 * X + 2 * X ^ 2 - 3 * X ^ 3 + 2 * X ^ 4 - X ^ 5) - (-2 + 3 * X - X ^ 2 + X ^ 3) * S : PowerSeries ℚ)⁻¹) * h2
  rw [key]
  ring

lemma hGF : X ^ 4 * G = F := by
  ext j
  rw [hFX, coeff_X_pow_mul', coeff_X_pow_mul']
  by_cases hj : 4 ≤ j
  · rw [if_pos hj, if_pos hj, G, coeff_mk, a_eq, hFX]
    have e : j - 4 + 4 = j := by omega
    rw [e, coeff_X_pow_mul', if_pos hj]
  · rw [if_neg hj, if_neg hj]

lemma hG : X ^ 4 * (2) * G = (2 - 5 * X + 2 * X ^ 2 - 3 * X ^ 3 + 2 * X ^ 4 - X ^ 5) + (-2 + 3 * X - X ^ 2 + X ^ 3) * S := by
  have e : X ^ 4 * (2) * G = (2) * (X ^ 4 * G) := by ring
  rw [e, hGF]
  exact hF

lemma dP : derivative ℚ (2 - 5 * X + 2 * X ^ 2 - 3 * X ^ 3 + 2 * X ^ 4 - X ^ 5 : PowerSeries ℚ) = -5 + 4 * X - 9 * X ^ 2 + 8 * X ^ 3 - 5 * X ^ 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dQ : derivative ℚ (-2 + 3 * X - X ^ 2 + X ^ 3 : PowerSeries ℚ) = 3 - 2 * X + 3 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dDl : derivative ℚ (1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4 : PowerSeries ℚ) = -2 - 2 * X - 6 * X ^ 2 + 4 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dD : derivative ℚ (X ^ 4 * (2) : PowerSeries ℚ) = 8 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring


lemma hE0 : (-8 * X ^ 4 + 28 * X ^ 5 - 20 * X ^ 6 + 16 * X ^ 7 - 36 * X ^ 8 + 16 * X ^ 9 - 12 * X ^ 10 + 4 * X ^ 11) * derivative ℚ G + (-32 * X ^ 3 + 92 * X ^ 4 - 44 * X ^ 5 + 32 * X ^ 6 - 52 * X ^ 7 + 16 * X ^ 8 + 4 * X ^ 9 - 4 * X ^ 10) * G = -40 * X ^ 4 + 24 * X ^ 5 - 48 * X ^ 6 - 8 * X ^ 7 + 24 * X ^ 8 := by
  have h := ode S R (X ^ 4 * (2)) (2 - 5 * X + 2 * X ^ 2 - 3 * X ^ 3 + 2 * X ^ 4 - X ^ 5) (-2 + 3 * X - X ^ 2 + X ^ 3) G hS hG
  rw [dP, dQ, dD] at h
  unfold R at h
  rw [dDl] at h
  linear_combination h

lemma hE1 : (-8 * X ^ 4 + 28 * X ^ 5 - 20 * X ^ 6 + 16 * X ^ 7 - 36 * X ^ 8 + 16 * X ^ 9 - 12 * X ^ 10 + 4 * X ^ 11) * derivative ℚ (derivative ℚ G) + (-64 * X ^ 3 + 232 * X ^ 4 - 164 * X ^ 5 + 144 * X ^ 6 - 340 * X ^ 7 + 160 * X ^ 8 - 116 * X ^ 9 + 40 * X ^ 10) * derivative ℚ G + (-96 * X ^ 2 + 368 * X ^ 3 - 220 * X ^ 4 + 192 * X ^ 5 - 364 * X ^ 6 + 128 * X ^ 7 + 36 * X ^ 8 - 40 * X ^ 9) * G
    = -160 * X ^ 3 + 120 * X ^ 4 - 288 * X ^ 5 - 56 * X ^ 6 + 192 * X ^ 7 := by
  have h := congrArg (derivative ℚ) hE0
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero] at h
  push_cast at h
  linear_combination h


lemma hu : (-8 + 28 * X - 20 * X ^ 2 + 16 * X ^ 3 - 36 * X ^ 4 + 16 * X ^ 5 - 12 * X ^ 6 + 4 * X ^ 7 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma hT : (-2176 * X ^ 2 + 6616 * X ^ 3 - 2352 * X ^ 4 + 2088 * X ^ 5 - 6704 * X ^ 6 + 2264 * X ^ 7) * derivative ℚ (derivative ℚ G) + (-2398 * X + 7487 * X ^ 2 + 1280 * X ^ 3 + 8545 * X ^ 4 - 14572 * X ^ 5 + 5043 * X ^ 6) * derivative ℚ G + (33928 - 64847 * X + 6702 * X ^ 2 + 17101 * X ^ 3 + 4486 * X ^ 4 - 5043 * X ^ 5) * G - (31530 * X - 7800 * X ^ 2 + 3090 * X ^ 3) = 0 := by
  have hc : (X ^ 4 * (-8 + 28 * X - 20 * X ^ 2 + 16 * X ^ 3 - 36 * X ^ 4 + 16 * X ^ 5 - 12 * X ^ 6 + 4 * X ^ 7) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu
  have hm : (X ^ 4 * (-8 + 28 * X - 20 * X ^ 2 + 16 * X ^ 3 - 36 * X ^ 4 + 16 * X ^ 5 - 12 * X ^ 6 + 4 * X ^ 7)) ^ 2 * ((-2176 * X ^ 2 + 6616 * X ^ 3 - 2352 * X ^ 4 + 2088 * X ^ 5 - 6704 * X ^ 6 + 2264 * X ^ 7) * derivative ℚ (derivative ℚ G) + (-2398 * X + 7487 * X ^ 2 + 1280 * X ^ 3 + 8545 * X ^ 4 - 14572 * X ^ 5 + 5043 * X ^ 6) * derivative ℚ G + (33928 - 64847 * X + 6702 * X ^ 2 + 17101 * X ^ 3 + 4486 * X ^ 4 - 5043 * X ^ 5) * G - (31530 * X - 7800 * X ^ 2 + 3090 * X ^ 3)) = 0 := by
    linear_combination (-120080 * X ^ 5 + 801216 * X ^ 6 - 1794948 * X ^ 7 + 1857036 * X ^ 8 - 2455388 * X ^ 9 + 4072264 * X ^ 10 - 3364180 * X ^ 11 + 2556820 * X ^ 12 - 2720340 * X ^ 13 + 1666568 * X ^ 14 - 933692 * X ^ 15 + 411980 * X ^ 16 - 70388 * X ^ 17) * hE0 + (17408 * X ^ 6 - 113856 * X ^ 7 + 247584 * X ^ 8 - 249696 * X ^ 9 + 343328 * X ^ 10 - 558208 * X ^ 11 + 447520 * X ^ 12 - 353440 * X ^ 13 + 365664 * X ^ 14 - 223232 * X ^ 15 + 125024 * X ^ 16 - 53984 * X ^ 17 + 9056 * X ^ 18) * hE1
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


lemma hTC : C (-2176 : ℚ) * (X ^ 2 * dn 2 (PowerSeries.mk a))
      + C (6616 : ℚ) * (X ^ 3 * dn 2 (PowerSeries.mk a))
      + C (-2352 : ℚ) * (X ^ 4 * dn 2 (PowerSeries.mk a))
      + C (2088 : ℚ) * (X ^ 5 * dn 2 (PowerSeries.mk a))
      + C (-6704 : ℚ) * (X ^ 6 * dn 2 (PowerSeries.mk a))
      + C (2264 : ℚ) * (X ^ 7 * dn 2 (PowerSeries.mk a))
      + C (-2398 : ℚ) * (X ^ 1 * dn 1 (PowerSeries.mk a))
      + C (7487 : ℚ) * (X ^ 2 * dn 1 (PowerSeries.mk a))
      + C (1280 : ℚ) * (X ^ 3 * dn 1 (PowerSeries.mk a))
      + C (8545 : ℚ) * (X ^ 4 * dn 1 (PowerSeries.mk a))
      + C (-14572 : ℚ) * (X ^ 5 * dn 1 (PowerSeries.mk a))
      + C (5043 : ℚ) * (X ^ 6 * dn 1 (PowerSeries.mk a))
      + C (33928 : ℚ) * (X ^ 0 * dn 0 (PowerSeries.mk a))
      + C (-64847 : ℚ) * (X ^ 1 * dn 0 (PowerSeries.mk a))
      + C (6702 : ℚ) * (X ^ 2 * dn 0 (PowerSeries.mk a))
      + C (17101 : ℚ) * (X ^ 3 * dn 0 (PowerSeries.mk a))
      + C (4486 : ℚ) * (X ^ 4 * dn 0 (PowerSeries.mk a))
      + C (-5043 : ℚ) * (X ^ 5 * dn 0 (PowerSeries.mk a))
      - (C (31530 : ℚ) * X ^ 1 + C (-7800 : ℚ) * X ^ 2 + C (3090 : ℚ) * X ^ 3) = 0 := by
  have h := hT
  simp only [dn0, dn1, dn2, dn3]
  simp only [map_ofNat, map_neg, map_one]
  linear_combination h


lemma hrec (N : ℕ) :
    (-2176 * ((N : ℚ) + 6) ^ 2 - 222 * ((N : ℚ) + 6) + 33928) * a (N + 6)
      + (6616 * ((N : ℚ) + 6) ^ 2 - 12361 * ((N : ℚ) + 6) - 59102) * a (N + 5)
      + (-2352 * ((N : ℚ) + 6) ^ 2 + 13040 * ((N : ℚ) + 6) - 9970) * a (N + 4)
      + (2088 * ((N : ℚ) + 6) ^ 2 - 6071 * ((N : ℚ) + 6) + 16522) * a (N + 3)
      + (-6704 * ((N : ℚ) + 6) ^ 2 + 45764 * ((N : ℚ) + 6) - 71306) * a (N + 2)
      + (2264 * ((N : ℚ) + 6) ^ 2 - 19861 * ((N : ℚ) + 6) + 37662) * a (N + 1) = 0 := by
  have h := congrArg (coeff (N + 6)) hTC
  have e0_2 := coeff_term a 0 2 2 (N + 6) rfl (by omega)
  have e1_2 := coeff_term a 1 2 3 (N + 6) rfl (by omega)
  have e2_2 := coeff_term a 2 2 4 (N + 6) rfl (by omega)
  have e3_2 := coeff_term a 3 2 5 (N + 6) rfl (by omega)
  have e4_2 := coeff_term a 4 2 6 (N + 6) rfl (by omega)
  have e5_2 := coeff_term a 5 2 7 (N + 6) rfl (by omega)
  have e0_1 := coeff_term a 0 1 1 (N + 6) rfl (by omega)
  have e1_1 := coeff_term a 1 1 2 (N + 6) rfl (by omega)
  have e2_1 := coeff_term a 2 1 3 (N + 6) rfl (by omega)
  have e3_1 := coeff_term a 3 1 4 (N + 6) rfl (by omega)
  have e4_1 := coeff_term a 4 1 5 (N + 6) rfl (by omega)
  have e5_1 := coeff_term a 5 1 6 (N + 6) rfl (by omega)
  have e0_0 := coeff_term a 0 0 0 (N + 6) rfl (by omega)
  have e1_0 := coeff_term a 1 0 1 (N + 6) rfl (by omega)
  have e2_0 := coeff_term a 2 0 2 (N + 6) rfl (by omega)
  have e3_0 := coeff_term a 3 0 3 (N + 6) rfl (by omega)
  have e4_0 := coeff_term a 4 0 4 (N + 6) rfl (by omega)
  have e5_0 := coeff_term a 5 0 5 (N + 6) rfl (by omega)
  have s1 : coeff (N + 6) (X ^ 1 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s2 : coeff (N + 6) (X ^ 2 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s3 : coeff (N + 6) (X ^ 3 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have t1 : N + 6 - 1 = N + 5 := by omega
  have t2 : N + 6 - 2 = N + 4 := by omega
  have t3 : N + 6 - 3 = N + 3 := by omega
  have t4 : N + 6 - 4 = N + 2 := by omega
  have t5 : N + 6 - 5 = N + 1 := by omega
  simp only [LinearMap.map_add, LinearMap.map_sub, coeff_C_mul, e0_2, e1_2, e2_2, e3_2, e4_2, e5_2, e0_1, e1_1, e2_1, e3_1, e4_1, e5_1, e0_0, e1_0, e2_0, e3_0, e4_0, e5_0, s1, s2, s3, LinearMap.map_zero,
    mul_zero, sub_zero, add_zero] at h
  simp only [t1, t2, t3, t4, t5, Nat.sub_zero, df1, df2, df3, Nat.descFactorial_zero, Nat.cast_one,
    mul_one] at h
  push_cast at h
  linear_combination h

end OMA.P128096

theorem OMA.solution : type_of% @OMA.S_oeis_a128096.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 6 := ⟨n - 6, by omega⟩
  have h := OMA.P128096.hrec N
  have t1 : N + 6 - 1 = N + 5 := by omega
  have t2 : N + 6 - 2 = N + 4 := by omega
  have t3 : N + 6 - 3 = N + 3 := by omega
  have t4 : N + 6 - 4 = N + 2 := by omega
  have t5 : N + 6 - 5 = N + 1 := by omega
  simp only [t1, t2, t3, t4, t5]
  push_cast
  linear_combination h
