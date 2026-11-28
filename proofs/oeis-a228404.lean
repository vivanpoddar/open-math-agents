import OMAStatements.S_oeis_a228404
import Mathlib

namespace OMA.P228404

open PowerSeries OMA.S_oeis_a228404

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
noncomputable def F : PowerSeries ℚ := ((1 - 4 * X + 4 * X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4) + (-1 + 2 * X - 2 * X ^ 2) * S) * (2 : PowerSeries ℚ)⁻¹

lemma hD0 : constantCoeff (2 : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hF : (2) * F = (1 - 4 * X + 4 * X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4) + (-1 + 2 * X - 2 * X ^ 2) * S := by
  unfold F
  rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ hD0, mul_one]

lemma a_eq (j : ℕ) : a j = coeff (j + 3) F := by
  unfold a F
  congr 1
  try ring


lemma hconj : constantCoeff ((1 - 4 * X + 4 * X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4) - (-1 + 2 * X - 2 * X ^ 2) * S : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hFX : F = X ^ 3 * ((4 - 8 * X + 16 * X ^ 2 - 12 * X ^ 3 + 8 * X ^ 4 + 4 * X ^ 5) * ((1 - 4 * X + 4 * X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4) - (-1 + 2 * X - 2 * X ^ 2) * S : PowerSeries ℚ)⁻¹ * (2 : PowerSeries ℚ)⁻¹) := by
  have h1 := PowerSeries.mul_inv_cancel _ hconj
  have h2 := hS
  unfold F
  unfold R at h2
  have key : ((1 - 4 * X + 4 * X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4) + (-1 + 2 * X - 2 * X ^ 2) * S) = X ^ 3 * ((4 - 8 * X + 16 * X ^ 2 - 12 * X ^ 3 + 8 * X ^ 4 + 4 * X ^ 5) * ((1 - 4 * X + 4 * X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4) - (-1 + 2 * X - 2 * X ^ 2) * S : PowerSeries ℚ)⁻¹) := by
    linear_combination (-((1 - 4 * X + 4 * X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4) + (-1 + 2 * X - 2 * X ^ 2) * S)) * h1
      + (-((-1 + 2 * X - 2 * X ^ 2 : PowerSeries ℚ) ^ 2) * ((1 - 4 * X + 4 * X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4) - (-1 + 2 * X - 2 * X ^ 2) * S : PowerSeries ℚ)⁻¹) * h2
  rw [key]
  ring

lemma hGF : X ^ 3 * G = F := by
  ext j
  rw [hFX, coeff_X_pow_mul', coeff_X_pow_mul']
  by_cases hj : 3 ≤ j
  · rw [if_pos hj, if_pos hj, G, coeff_mk, a_eq, hFX]
    have e : j - 3 + 3 = j := by omega
    rw [e, coeff_X_pow_mul', if_pos hj]
  · rw [if_neg hj, if_neg hj]

lemma hG : X ^ 3 * (2) * G = (1 - 4 * X + 4 * X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4) + (-1 + 2 * X - 2 * X ^ 2) * S := by
  have e : X ^ 3 * (2) * G = (2) * (X ^ 3 * G) := by ring
  rw [e, hGF]
  exact hF

lemma dP : derivative ℚ (1 - 4 * X + 4 * X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4 : PowerSeries ℚ) = -4 + 8 * X - 6 * X ^ 2 - 8 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dQ : derivative ℚ (-1 + 2 * X - 2 * X ^ 2 : PowerSeries ℚ) = 2 - 4 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dDl : derivative ℚ (1 - 4 * X : PowerSeries ℚ) = -4 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dD : derivative ℚ (X ^ 3 * (2) : PowerSeries ℚ) = 6 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring


lemma hE0 : (-4 * X ^ 3 + 24 * X ^ 4 - 40 * X ^ 5 + 32 * X ^ 6) * derivative ℚ G + (-12 * X ^ 2 + 56 * X ^ 3 - 56 * X ^ 4 + 16 * X ^ 5) * G = -12 * X ^ 2 + 24 * X ^ 3 - 56 * X ^ 4 + 80 * X ^ 5 - 48 * X ^ 6 := by
  have h := ode S R (X ^ 3 * (2)) (1 - 4 * X + 4 * X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4) (-1 + 2 * X - 2 * X ^ 2) G hS hG
  rw [dP, dQ, dD] at h
  unfold R at h
  rw [dDl] at h
  linear_combination h

lemma hE1 : (-4 * X ^ 3 + 24 * X ^ 4 - 40 * X ^ 5 + 32 * X ^ 6) * derivative ℚ (derivative ℚ G) + (-24 * X ^ 2 + 152 * X ^ 3 - 256 * X ^ 4 + 208 * X ^ 5) * derivative ℚ G + (-24 * X + 168 * X ^ 2 - 224 * X ^ 3 + 80 * X ^ 4) * G
    = -24 * X + 72 * X ^ 2 - 224 * X ^ 3 + 400 * X ^ 4 - 288 * X ^ 5 := by
  have h := congrArg (derivative ℚ) hE0
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero] at h
  push_cast at h
  linear_combination h


lemma hu : (-4 + 24 * X - 40 * X ^ 2 + 32 * X ^ 3 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma hT : (-5 * X ^ 2 - 5 * X ^ 3 - 5 * X ^ 4 - 5 * X ^ 5 - 5 * X ^ 6 - 5 * X ^ 7 + 27300 * X ^ 8) * derivative ℚ (derivative ℚ G) + (-10 * X - 20 * X ^ 2 - 30 * X ^ 3 + 19994 * X ^ 4 - 104198 * X ^ 5 + 130098 * X ^ 6 + 13650 * X ^ 7) * derivative ℚ G + (30 + 80 * X + 210 * X ^ 2 + 60762 * X ^ 3 - 230038 * X ^ 4 + 141834 * X ^ 5 - 13650 * X ^ 6) * G - (30 + 120 * X + 330 * X ^ 2 + 60642 * X ^ 3 - 72966 * X ^ 4 + 247002 * X ^ 5 - 258282 * X ^ 6) = 0 := by
  have hc : (X ^ 3 * (-4 + 24 * X - 40 * X ^ 2 + 32 * X ^ 3) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu
  have hm : (X ^ 3 * (-4 + 24 * X - 40 * X ^ 2 + 32 * X ^ 3)) ^ 2 * ((-5 * X ^ 2 - 5 * X ^ 3 - 5 * X ^ 4 - 5 * X ^ 5 - 5 * X ^ 6 - 5 * X ^ 7 + 27300 * X ^ 8) * derivative ℚ (derivative ℚ G) + (-10 * X - 20 * X ^ 2 - 30 * X ^ 3 + 19994 * X ^ 4 - 104198 * X ^ 5 + 130098 * X ^ 6 + 13650 * X ^ 7) * derivative ℚ G + (30 + 80 * X + 210 * X ^ 2 + 60762 * X ^ 3 - 230038 * X ^ 4 + 141834 * X ^ 5 - 13650 * X ^ 6) * G - (30 + 120 * X + 330 * X ^ 2 + 60642 * X ^ 3 - 72966 * X ^ 4 + 247002 * X ^ 5 - 258282 * X ^ 6)) = 0 := by
    linear_combination (-80 * X ^ 4 + 480 * X ^ 5 - 600 * X ^ 6 - 79816 * X ^ 7 + 897608 * X ^ 8 - 3821464 * X ^ 9 + 8531200 * X ^ 10 - 12360496 * X ^ 11 + 10606976 * X ^ 12 - 5241600 * X ^ 13) * hE0 + (20 * X ^ 5 - 100 * X ^ 6 + 100 * X ^ 7 - 60 * X ^ 8 - 60 * X ^ 9 - 60 * X ^ 10 - 109280 * X ^ 11 + 655240 * X ^ 12 - 1092160 * X ^ 13 + 873600 * X ^ 14) * hE1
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

lemma df4 (t : ℕ) :
    (t.descFactorial 4 : ℚ) = t * ((t : ℚ) - 1) * ((t : ℚ) - 2) * ((t : ℚ) - 3) := by
  rcases t with _ | _ | _ | t
  · simp
  · simp [Nat.descFactorial]
  · simp [Nat.descFactorial]
  · rw [Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ,
      Nat.descFactorial_one]
    push_cast
    ring

lemma df5 (t : ℕ) :
    (t.descFactorial 5 : ℚ)
      = t * ((t : ℚ) - 1) * ((t : ℚ) - 2) * ((t : ℚ) - 3) * ((t : ℚ) - 4) := by
  rcases t with _ | _ | _ | _ | t
  · simp
  · simp [Nat.descFactorial]
  · simp [Nat.descFactorial]
  · simp [Nat.descFactorial]
  · rw [Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ,
      Nat.succ_descFactorial_succ, Nat.descFactorial_one]
    push_cast
    ring

lemma dn4 : dn 4 (PowerSeries.mk a)
    = derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))) := rfl

lemma dn5 : dn 5 (PowerSeries.mk a)
    = derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) := rfl

lemma dn0 : dn 0 (PowerSeries.mk a) = G := rfl

lemma dn1 : dn 1 (PowerSeries.mk a) = derivative ℚ G := rfl

lemma dn2 : dn 2 (PowerSeries.mk a) = derivative ℚ (derivative ℚ G) := rfl

lemma dn3 : dn 3 (PowerSeries.mk a) = derivative ℚ (derivative ℚ (derivative ℚ G)) := rfl


lemma hTC : C (-5 : ℚ) * (X ^ 2 * dn 2 (PowerSeries.mk a))
      + C (-5 : ℚ) * (X ^ 3 * dn 2 (PowerSeries.mk a))
      + C (-5 : ℚ) * (X ^ 4 * dn 2 (PowerSeries.mk a))
      + C (-5 : ℚ) * (X ^ 5 * dn 2 (PowerSeries.mk a))
      + C (-5 : ℚ) * (X ^ 6 * dn 2 (PowerSeries.mk a))
      + C (-5 : ℚ) * (X ^ 7 * dn 2 (PowerSeries.mk a))
      + C (27300 : ℚ) * (X ^ 8 * dn 2 (PowerSeries.mk a))
      + C (-10 : ℚ) * (X ^ 1 * dn 1 (PowerSeries.mk a))
      + C (-20 : ℚ) * (X ^ 2 * dn 1 (PowerSeries.mk a))
      + C (-30 : ℚ) * (X ^ 3 * dn 1 (PowerSeries.mk a))
      + C (19994 : ℚ) * (X ^ 4 * dn 1 (PowerSeries.mk a))
      + C (-104198 : ℚ) * (X ^ 5 * dn 1 (PowerSeries.mk a))
      + C (130098 : ℚ) * (X ^ 6 * dn 1 (PowerSeries.mk a))
      + C (13650 : ℚ) * (X ^ 7 * dn 1 (PowerSeries.mk a))
      + C (30 : ℚ) * (X ^ 0 * dn 0 (PowerSeries.mk a))
      + C (80 : ℚ) * (X ^ 1 * dn 0 (PowerSeries.mk a))
      + C (210 : ℚ) * (X ^ 2 * dn 0 (PowerSeries.mk a))
      + C (60762 : ℚ) * (X ^ 3 * dn 0 (PowerSeries.mk a))
      + C (-230038 : ℚ) * (X ^ 4 * dn 0 (PowerSeries.mk a))
      + C (141834 : ℚ) * (X ^ 5 * dn 0 (PowerSeries.mk a))
      + C (-13650 : ℚ) * (X ^ 6 * dn 0 (PowerSeries.mk a))
      - (C (30 : ℚ) * X ^ 0 + C (120 : ℚ) * X ^ 1 + C (330 : ℚ) * X ^ 2 + C (60642 : ℚ) * X ^ 3
        + C (-72966 : ℚ) * X ^ 4 + C (247002 : ℚ) * X ^ 5 + C (-258282 : ℚ) * X ^ 6) = 0 := by
  have h := hT
  simp only [dn0, dn1, dn2, dn3, dn4, dn5]
  simp only [map_ofNat, map_neg, map_one]
  linear_combination h


lemma hrec (N : ℕ) :
    (-5 * ((N : ℚ) + 7) ^ 2 - 5 * ((N : ℚ) + 7) + 30) * a (N + 7)
      + (-5 * ((N : ℚ) + 7) ^ 2 - 5 * ((N : ℚ) + 7) + 90) * a (N + 6)
      + (-5 * ((N : ℚ) + 7) ^ 2 - 5 * ((N : ℚ) + 7) + 240) * a (N + 5)
      + (-5 * ((N : ℚ) + 7) ^ 2 + 20029 * ((N : ℚ) + 7) + 720) * a (N + 4)
      + (-5 * ((N : ℚ) + 7) ^ 2 - 104153 * ((N : ℚ) + 7) + 186654) * a (N + 3)
      + (-5 * ((N : ℚ) + 7) ^ 2 + 130153 * ((N : ℚ) + 7) - 508806) * a (N + 2)
      + (27300 * ((N : ℚ) + 7) ^ 2 - 341250 * ((N : ℚ) + 7) + 1051050) * a (N + 1) = 0 := by
  have h := congrArg (coeff (N + 7)) hTC
  have e0_2 := coeff_term a 0 2 2 (N + 7) rfl (by omega)
  have e1_2 := coeff_term a 1 2 3 (N + 7) rfl (by omega)
  have e2_2 := coeff_term a 2 2 4 (N + 7) rfl (by omega)
  have e3_2 := coeff_term a 3 2 5 (N + 7) rfl (by omega)
  have e4_2 := coeff_term a 4 2 6 (N + 7) rfl (by omega)
  have e5_2 := coeff_term a 5 2 7 (N + 7) rfl (by omega)
  have e6_2 := coeff_term a 6 2 8 (N + 7) rfl (by omega)
  have e0_1 := coeff_term a 0 1 1 (N + 7) rfl (by omega)
  have e1_1 := coeff_term a 1 1 2 (N + 7) rfl (by omega)
  have e2_1 := coeff_term a 2 1 3 (N + 7) rfl (by omega)
  have e3_1 := coeff_term a 3 1 4 (N + 7) rfl (by omega)
  have e4_1 := coeff_term a 4 1 5 (N + 7) rfl (by omega)
  have e5_1 := coeff_term a 5 1 6 (N + 7) rfl (by omega)
  have e6_1 := coeff_term a 6 1 7 (N + 7) rfl (by omega)
  have e0_0 := coeff_term a 0 0 0 (N + 7) rfl (by omega)
  have e1_0 := coeff_term a 1 0 1 (N + 7) rfl (by omega)
  have e2_0 := coeff_term a 2 0 2 (N + 7) rfl (by omega)
  have e3_0 := coeff_term a 3 0 3 (N + 7) rfl (by omega)
  have e4_0 := coeff_term a 4 0 4 (N + 7) rfl (by omega)
  have e5_0 := coeff_term a 5 0 5 (N + 7) rfl (by omega)
  have e6_0 := coeff_term a 6 0 6 (N + 7) rfl (by omega)
  have s0 : coeff (N + 7) (X ^ 0 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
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
  have s6 : coeff (N + 7) (X ^ 6 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have t1 : N + 7 - 1 = N + 6 := by omega
  have t2 : N + 7 - 2 = N + 5 := by omega
  have t3 : N + 7 - 3 = N + 4 := by omega
  have t4 : N + 7 - 4 = N + 3 := by omega
  have t5 : N + 7 - 5 = N + 2 := by omega
  have t6 : N + 7 - 6 = N + 1 := by omega
  simp only [LinearMap.map_add, LinearMap.map_sub, coeff_C_mul, e0_2, e1_2, e2_2, e3_2, e4_2, e5_2, e6_2, e0_1, e1_1, e2_1, e3_1, e4_1, e5_1, e6_1, e0_0, e1_0, e2_0, e3_0, e4_0, e5_0, e6_0, s0, s1, s2, s3, s4, s5, s6, LinearMap.map_zero,
    mul_zero, sub_zero, add_zero] at h
  simp only [t1, t2, t3, t4, t5, t6, Nat.sub_zero, df1, df2, df3, df4, df5, Nat.descFactorial_zero, Nat.cast_one,
    mul_one] at h
  push_cast at h
  linear_combination h

end OMA.P228404

theorem OMA.solution : type_of% @OMA.S_oeis_a228404.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 7 := ⟨n - 7, by omega⟩
  have h := OMA.P228404.hrec N
  have t1 : N + 7 - 1 = N + 6 := by omega
  have t2 : N + 7 - 2 = N + 5 := by omega
  have t3 : N + 7 - 3 = N + 4 := by omega
  have t4 : N + 7 - 4 = N + 3 := by omega
  have t5 : N + 7 - 5 = N + 2 := by omega
  have t6 : N + 7 - 6 = N + 1 := by omega
  simp only [t1, t2, t3, t4, t5, t6]
  push_cast
  linear_combination h
