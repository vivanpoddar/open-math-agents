import OMAStatements.S_oeis_a190169
import Mathlib

namespace OMA.P190169

open PowerSeries OMA.S_oeis_a190169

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
noncomputable def F : PowerSeries ℚ := ((-1 + 3 * X - 2 * X ^ 2 + 3 * X ^ 3 - 2 * X ^ 4 + 3 * X ^ 5 - X ^ 6) + (1 - 2 * X + X ^ 2 - 2 * X ^ 3 + X ^ 4) * S) * (2 - 6 * X + 4 * X ^ 2 - 6 * X ^ 3 + 4 * X ^ 4 - 6 * X ^ 5 + 2 * X ^ 6 : PowerSeries ℚ)⁻¹

lemma hD0 : constantCoeff (2 - 6 * X + 4 * X ^ 2 - 6 * X ^ 3 + 4 * X ^ 4 - 6 * X ^ 5 + 2 * X ^ 6 : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hF : (2 - 6 * X + 4 * X ^ 2 - 6 * X ^ 3 + 4 * X ^ 4 - 6 * X ^ 5 + 2 * X ^ 6) * F = (-1 + 3 * X - 2 * X ^ 2 + 3 * X ^ 3 - 2 * X ^ 4 + 3 * X ^ 5 - X ^ 6) + (1 - 2 * X + X ^ 2 - 2 * X ^ 3 + X ^ 4) * S := by
  unfold F
  rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ hD0, mul_one]

lemma a_eq (j : ℕ) : a j = coeff (j + 1) F := by
  unfold a F
  congr 1
  try ring


lemma hconj : constantCoeff ((-1 + 3 * X - 2 * X ^ 2 + 3 * X ^ 3 - 2 * X ^ 4 + 3 * X ^ 5 - X ^ 6) - (1 - 2 * X + X ^ 2 - 2 * X ^ 3 + X ^ 4) * S : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hFX : F = X ^ 1 * ((-4 * X ^ 3 + 8 * X ^ 4 + 4 * X ^ 5 + 8 * X ^ 6 - 4 * X ^ 7) * ((-1 + 3 * X - 2 * X ^ 2 + 3 * X ^ 3 - 2 * X ^ 4 + 3 * X ^ 5 - X ^ 6) - (1 - 2 * X + X ^ 2 - 2 * X ^ 3 + X ^ 4) * S : PowerSeries ℚ)⁻¹ * (2 - 6 * X + 4 * X ^ 2 - 6 * X ^ 3 + 4 * X ^ 4 - 6 * X ^ 5 + 2 * X ^ 6 : PowerSeries ℚ)⁻¹) := by
  have h1 := PowerSeries.mul_inv_cancel _ hconj
  have h2 := hS
  unfold F
  unfold R at h2
  have key : ((-1 + 3 * X - 2 * X ^ 2 + 3 * X ^ 3 - 2 * X ^ 4 + 3 * X ^ 5 - X ^ 6) + (1 - 2 * X + X ^ 2 - 2 * X ^ 3 + X ^ 4) * S) = X ^ 1 * ((-4 * X ^ 3 + 8 * X ^ 4 + 4 * X ^ 5 + 8 * X ^ 6 - 4 * X ^ 7) * ((-1 + 3 * X - 2 * X ^ 2 + 3 * X ^ 3 - 2 * X ^ 4 + 3 * X ^ 5 - X ^ 6) - (1 - 2 * X + X ^ 2 - 2 * X ^ 3 + X ^ 4) * S : PowerSeries ℚ)⁻¹) := by
    linear_combination (-((-1 + 3 * X - 2 * X ^ 2 + 3 * X ^ 3 - 2 * X ^ 4 + 3 * X ^ 5 - X ^ 6) + (1 - 2 * X + X ^ 2 - 2 * X ^ 3 + X ^ 4) * S)) * h1
      + (-((1 - 2 * X + X ^ 2 - 2 * X ^ 3 + X ^ 4 : PowerSeries ℚ) ^ 2) * ((-1 + 3 * X - 2 * X ^ 2 + 3 * X ^ 3 - 2 * X ^ 4 + 3 * X ^ 5 - X ^ 6) - (1 - 2 * X + X ^ 2 - 2 * X ^ 3 + X ^ 4) * S : PowerSeries ℚ)⁻¹) * h2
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

lemma hG : X ^ 1 * (2 - 6 * X + 4 * X ^ 2 - 6 * X ^ 3 + 4 * X ^ 4 - 6 * X ^ 5 + 2 * X ^ 6) * G = (-1 + 3 * X - 2 * X ^ 2 + 3 * X ^ 3 - 2 * X ^ 4 + 3 * X ^ 5 - X ^ 6) + (1 - 2 * X + X ^ 2 - 2 * X ^ 3 + X ^ 4) * S := by
  have e : X ^ 1 * (2 - 6 * X + 4 * X ^ 2 - 6 * X ^ 3 + 4 * X ^ 4 - 6 * X ^ 5 + 2 * X ^ 6) * G = (2 - 6 * X + 4 * X ^ 2 - 6 * X ^ 3 + 4 * X ^ 4 - 6 * X ^ 5 + 2 * X ^ 6) * (X ^ 1 * G) := by ring
  rw [e, hGF]
  exact hF

lemma dP : derivative ℚ (-1 + 3 * X - 2 * X ^ 2 + 3 * X ^ 3 - 2 * X ^ 4 + 3 * X ^ 5 - X ^ 6 : PowerSeries ℚ) = 3 - 4 * X + 9 * X ^ 2 - 8 * X ^ 3 + 15 * X ^ 4 - 6 * X ^ 5 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dQ : derivative ℚ (1 - 2 * X + X ^ 2 - 2 * X ^ 3 + X ^ 4 : PowerSeries ℚ) = -2 + 2 * X - 6 * X ^ 2 + 4 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dDl : derivative ℚ (1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4 : PowerSeries ℚ) = -2 - 2 * X - 6 * X ^ 2 + 4 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dD : derivative ℚ (X ^ 1 * (2 - 6 * X + 4 * X ^ 2 - 6 * X ^ 3 + 4 * X ^ 4 - 6 * X ^ 5 + 2 * X ^ 6) : PowerSeries ℚ) = 2 - 12 * X + 12 * X ^ 2 - 24 * X ^ 3 + 20 * X ^ 4 - 36 * X ^ 5 + 14 * X ^ 6 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring


lemma hE0 : (4 * X - 28 * X ^ 2 + 72 * X ^ 3 - 108 * X ^ 4 + 172 * X ^ 5 - 248 * X ^ 6 + 268 * X ^ 7 - 300 * X ^ 8 + 268 * X ^ 9 - 248 * X ^ 10 + 172 * X ^ 11 - 108 * X ^ 12 + 72 * X ^ 13 - 28 * X ^ 14 + 4 * X ^ 15) * derivative ℚ G + (4 - 28 * X + 72 * X ^ 2 - 108 * X ^ 3 + 140 * X ^ 4 - 184 * X ^ 5 + 332 * X ^ 6 - 300 * X ^ 7 + 204 * X ^ 8 - 312 * X ^ 9 + 204 * X ^ 10 - 108 * X ^ 11 + 72 * X ^ 12 - 28 * X ^ 13 + 4 * X ^ 14) * G = 16 * X ^ 3 - 32 * X ^ 4 - 32 * X ^ 5 + 32 * X ^ 7 + 32 * X ^ 8 - 16 * X ^ 9 := by
  have h := ode S R (X ^ 1 * (2 - 6 * X + 4 * X ^ 2 - 6 * X ^ 3 + 4 * X ^ 4 - 6 * X ^ 5 + 2 * X ^ 6)) (-1 + 3 * X - 2 * X ^ 2 + 3 * X ^ 3 - 2 * X ^ 4 + 3 * X ^ 5 - X ^ 6) (1 - 2 * X + X ^ 2 - 2 * X ^ 3 + X ^ 4) G hS hG
  rw [dP, dQ, dD] at h
  unfold R at h
  rw [dDl] at h
  linear_combination h

lemma hE1 : (4 * X - 28 * X ^ 2 + 72 * X ^ 3 - 108 * X ^ 4 + 172 * X ^ 5 - 248 * X ^ 6 + 268 * X ^ 7 - 300 * X ^ 8 + 268 * X ^ 9 - 248 * X ^ 10 + 172 * X ^ 11 - 108 * X ^ 12 + 72 * X ^ 13 - 28 * X ^ 14 + 4 * X ^ 15) * derivative ℚ (derivative ℚ G) + (8 - 84 * X + 288 * X ^ 2 - 540 * X ^ 3 + 1000 * X ^ 4 - 1672 * X ^ 5 + 2208 * X ^ 6 - 2700 * X ^ 7 + 2616 * X ^ 8 - 2792 * X ^ 9 + 2096 * X ^ 10 - 1404 * X ^ 11 + 1008 * X ^ 12 - 420 * X ^ 13 + 64 * X ^ 14) * derivative ℚ G + (-28 + 144 * X - 324 * X ^ 2 + 560 * X ^ 3 - 920 * X ^ 4 + 1992 * X ^ 5 - 2100 * X ^ 6 + 1632 * X ^ 7 - 2808 * X ^ 8 + 2040 * X ^ 9 - 1188 * X ^ 10 + 864 * X ^ 11 - 364 * X ^ 12 + 56 * X ^ 13) * G
    = 48 * X ^ 2 - 128 * X ^ 3 - 160 * X ^ 4 + 224 * X ^ 6 + 256 * X ^ 7 - 144 * X ^ 8 := by
  have h := congrArg (derivative ℚ) hE0
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero] at h
  push_cast at h
  linear_combination h


lemma hu : (4 - 28 * X + 72 * X ^ 2 - 108 * X ^ 3 + 172 * X ^ 4 - 248 * X ^ 5 + 268 * X ^ 6 - 300 * X ^ 7 + 268 * X ^ 8 - 248 * X ^ 9 + 172 * X ^ 10 - 108 * X ^ 11 + 72 * X ^ 12 - 28 * X ^ 13 + 4 * X ^ 14 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma hT : (-X ^ 2 - X ^ 3 + 14 * X ^ 4 - 17 * X ^ 5 + 18 * X ^ 6 - 17 * X ^ 7 + 19 * X ^ 8 - 16 * X ^ 9 + 4 * X ^ 10) * derivative ℚ (derivative ℚ G) + (-X + 16 * X ^ 2 - 24 * X ^ 3 + 12 * X ^ 4 + 34 * X ^ 5 - 34 * X ^ 6 + 93 * X ^ 7 - 102 * X ^ 8 + 30 * X ^ 9) * derivative ℚ G + (1 + 18 * X - 52 * X ^ 2 + 46 * X ^ 3 + 14 * X ^ 4 + 55 * X ^ 6 - 70 * X ^ 7 + 22 * X ^ 8) * G - (-8 * X ^ 3) = 0 := by
  have hc : (X ^ 1 * (4 - 28 * X + 72 * X ^ 2 - 108 * X ^ 3 + 172 * X ^ 4 - 248 * X ^ 5 + 268 * X ^ 6 - 300 * X ^ 7 + 268 * X ^ 8 - 248 * X ^ 9 + 172 * X ^ 10 - 108 * X ^ 11 + 72 * X ^ 12 - 28 * X ^ 13 + 4 * X ^ 14) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu
  have hm : (X ^ 1 * (4 - 28 * X + 72 * X ^ 2 - 108 * X ^ 3 + 172 * X ^ 4 - 248 * X ^ 5 + 268 * X ^ 6 - 300 * X ^ 7 + 268 * X ^ 8 - 248 * X ^ 9 + 172 * X ^ 10 - 108 * X ^ 11 + 72 * X ^ 12 - 28 * X ^ 13 + 4 * X ^ 14)) ^ 2 * ((-X ^ 2 - X ^ 3 + 14 * X ^ 4 - 17 * X ^ 5 + 18 * X ^ 6 - 17 * X ^ 7 + 19 * X ^ 8 - 16 * X ^ 9 + 4 * X ^ 10) * derivative ℚ (derivative ℚ G) + (-X + 16 * X ^ 2 - 24 * X ^ 3 + 12 * X ^ 4 + 34 * X ^ 5 - 34 * X ^ 6 + 93 * X ^ 7 - 102 * X ^ 8 + 30 * X ^ 9) * derivative ℚ G + (1 + 18 * X - 52 * X ^ 2 + 46 * X ^ 3 + 14 * X ^ 4 + 55 * X ^ 6 - 70 * X ^ 7 + 22 * X ^ 8) * G - (-8 * X ^ 3)) = 0 := by
    linear_combination (4 * X ^ 2 + 16 * X ^ 3 - 524 * X ^ 4 + 3040 * X ^ 5 - 8972 * X ^ 6 + 18800 * X ^ 7 - 35296 * X ^ 8 + 59728 * X ^ 9 - 88732 * X ^ 10 + 119904 * X ^ 11 - 147636 * X ^ 12 + 169184 * X ^ 13 - 177108 * X ^ 14 + 169536 * X ^ 15 - 150896 * X ^ 16 + 122368 * X ^ 17 - 89988 * X ^ 18 + 58784 * X ^ 19 - 34332 * X ^ 20 + 17488 * X ^ 21 - 6580 * X ^ 22 + 1456 * X ^ 23 - 136 * X ^ 24) * hE0 + (-4 * X ^ 3 + 24 * X ^ 4 + 12 * X ^ 5 - 424 * X ^ 6 + 1492 * X ^ 7 - 3232 * X ^ 8 + 6072 * X ^ 9 - 10128 * X ^ 10 + 14764 * X ^ 11 - 19480 * X ^ 12 + 23252 * X ^ 13 - 25944 * X ^ 14 + 26332 * X ^ 15 - 24480 * X ^ 16 + 21144 * X ^ 17 - 16688 * X ^ 18 + 11972 * X ^ 19 - 7592 * X ^ 20 + 4332 * X ^ 21 - 2184 * X ^ 22 + 812 * X ^ 23 - 176 * X ^ 24 + 16 * X ^ 25) * hE1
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


lemma hTC : C (-1 : ℚ) * (X ^ 2 * dn 2 (PowerSeries.mk a))
      + C (-1 : ℚ) * (X ^ 3 * dn 2 (PowerSeries.mk a))
      + C (14 : ℚ) * (X ^ 4 * dn 2 (PowerSeries.mk a))
      + C (-17 : ℚ) * (X ^ 5 * dn 2 (PowerSeries.mk a))
      + C (18 : ℚ) * (X ^ 6 * dn 2 (PowerSeries.mk a))
      + C (-17 : ℚ) * (X ^ 7 * dn 2 (PowerSeries.mk a))
      + C (19 : ℚ) * (X ^ 8 * dn 2 (PowerSeries.mk a))
      + C (-16 : ℚ) * (X ^ 9 * dn 2 (PowerSeries.mk a))
      + C (4 : ℚ) * (X ^ 10 * dn 2 (PowerSeries.mk a))
      + C (-1 : ℚ) * (X ^ 1 * dn 1 (PowerSeries.mk a))
      + C (16 : ℚ) * (X ^ 2 * dn 1 (PowerSeries.mk a))
      + C (-24 : ℚ) * (X ^ 3 * dn 1 (PowerSeries.mk a))
      + C (12 : ℚ) * (X ^ 4 * dn 1 (PowerSeries.mk a))
      + C (34 : ℚ) * (X ^ 5 * dn 1 (PowerSeries.mk a))
      + C (-34 : ℚ) * (X ^ 6 * dn 1 (PowerSeries.mk a))
      + C (93 : ℚ) * (X ^ 7 * dn 1 (PowerSeries.mk a))
      + C (-102 : ℚ) * (X ^ 8 * dn 1 (PowerSeries.mk a))
      + C (30 : ℚ) * (X ^ 9 * dn 1 (PowerSeries.mk a))
      + C (1 : ℚ) * (X ^ 0 * dn 0 (PowerSeries.mk a))
      + C (18 : ℚ) * (X ^ 1 * dn 0 (PowerSeries.mk a))
      + C (-52 : ℚ) * (X ^ 2 * dn 0 (PowerSeries.mk a))
      + C (46 : ℚ) * (X ^ 3 * dn 0 (PowerSeries.mk a))
      + C (14 : ℚ) * (X ^ 4 * dn 0 (PowerSeries.mk a))
      + C (55 : ℚ) * (X ^ 6 * dn 0 (PowerSeries.mk a))
      + C (-70 : ℚ) * (X ^ 7 * dn 0 (PowerSeries.mk a))
      + C (22 : ℚ) * (X ^ 8 * dn 0 (PowerSeries.mk a))
      - (C (-8 : ℚ) * X ^ 3) = 0 := by
  have h := hT
  simp only [dn0, dn1, dn2, dn3]
  simp only [map_ofNat, map_neg, map_one]
  linear_combination h


lemma hrec (N : ℕ) :
    (-((N : ℚ) + 8) ^ 2 + 1) * a (N + 8)
      + (-((N : ℚ) + 8) ^ 2 + 19 * ((N : ℚ) + 8)) * a (N + 7)
      + (14 * ((N : ℚ) + 8) ^ 2 - 94 * ((N : ℚ) + 8) + 80) * a (N + 6)
      + (-17 * ((N : ℚ) + 8) ^ 2 + 131 * ((N : ℚ) + 8) - 194) * a (N + 5)
      + (18 * ((N : ℚ) + 8) ^ 2 - 128 * ((N : ℚ) + 8) + 238) * a (N + 4)
      + (-17 * ((N : ℚ) + 8) ^ 2 + 153 * ((N : ℚ) + 8) - 340) * a (N + 3)
      + (19 * ((N : ℚ) + 8) ^ 2 - 154 * ((N : ℚ) + 8) + 295) * a (N + 2)
      + (-16 * ((N : ℚ) + 8) ^ 2 + 138 * ((N : ℚ) + 8) - 252) * a (N + 1)
      + (4 * ((N : ℚ) + 8) ^ 2 - 38 * ((N : ℚ) + 8) + 70) * a N = 0 := by
  have h := congrArg (coeff (N + 8)) hTC
  have e0_2 := coeff_term a 0 2 2 (N + 8) rfl (by omega)
  have e1_2 := coeff_term a 1 2 3 (N + 8) rfl (by omega)
  have e2_2 := coeff_term a 2 2 4 (N + 8) rfl (by omega)
  have e3_2 := coeff_term a 3 2 5 (N + 8) rfl (by omega)
  have e4_2 := coeff_term a 4 2 6 (N + 8) rfl (by omega)
  have e5_2 := coeff_term a 5 2 7 (N + 8) rfl (by omega)
  have e6_2 := coeff_term a 6 2 8 (N + 8) rfl (by omega)
  have e7_2 := coeff_term a 7 2 9 (N + 8) rfl (by omega)
  have e8_2 := coeff_term a 8 2 10 (N + 8) rfl (by omega)
  have e0_1 := coeff_term a 0 1 1 (N + 8) rfl (by omega)
  have e1_1 := coeff_term a 1 1 2 (N + 8) rfl (by omega)
  have e2_1 := coeff_term a 2 1 3 (N + 8) rfl (by omega)
  have e3_1 := coeff_term a 3 1 4 (N + 8) rfl (by omega)
  have e4_1 := coeff_term a 4 1 5 (N + 8) rfl (by omega)
  have e5_1 := coeff_term a 5 1 6 (N + 8) rfl (by omega)
  have e6_1 := coeff_term a 6 1 7 (N + 8) rfl (by omega)
  have e7_1 := coeff_term a 7 1 8 (N + 8) rfl (by omega)
  have e8_1 := coeff_term a 8 1 9 (N + 8) rfl (by omega)
  have e0_0 := coeff_term a 0 0 0 (N + 8) rfl (by omega)
  have e1_0 := coeff_term a 1 0 1 (N + 8) rfl (by omega)
  have e2_0 := coeff_term a 2 0 2 (N + 8) rfl (by omega)
  have e3_0 := coeff_term a 3 0 3 (N + 8) rfl (by omega)
  have e4_0 := coeff_term a 4 0 4 (N + 8) rfl (by omega)
  have e6_0 := coeff_term a 6 0 6 (N + 8) rfl (by omega)
  have e7_0 := coeff_term a 7 0 7 (N + 8) rfl (by omega)
  have e8_0 := coeff_term a 8 0 8 (N + 8) rfl (by omega)
  have s3 : coeff (N + 8) (X ^ 3 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have t1 : N + 8 - 1 = N + 7 := by omega
  have t2 : N + 8 - 2 = N + 6 := by omega
  have t3 : N + 8 - 3 = N + 5 := by omega
  have t4 : N + 8 - 4 = N + 4 := by omega
  have t5 : N + 8 - 5 = N + 3 := by omega
  have t6 : N + 8 - 6 = N + 2 := by omega
  have t7 : N + 8 - 7 = N + 1 := by omega
  have t8 : N + 8 - 8 = N := by omega
  simp only [LinearMap.map_add, LinearMap.map_sub, coeff_C_mul, e0_2, e1_2, e2_2, e3_2, e4_2, e5_2, e6_2, e7_2, e8_2, e0_1, e1_1, e2_1, e3_1, e4_1, e5_1, e6_1, e7_1, e8_1, e0_0, e1_0, e2_0, e3_0, e4_0, e6_0, e7_0, e8_0, s3, LinearMap.map_zero,
    mul_zero, sub_zero, add_zero] at h
  simp only [t1, t2, t3, t4, t5, t6, t7, t8, Nat.sub_zero, df1, df2, df3, Nat.descFactorial_zero, Nat.cast_one,
    mul_one] at h
  push_cast at h
  linear_combination h

end OMA.P190169

theorem OMA.solution : type_of% @OMA.S_oeis_a190169.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 8 := ⟨n - 8, by omega⟩
  have h := OMA.P190169.hrec N
  have t1 : N + 8 - 1 = N + 7 := by omega
  have t2 : N + 8 - 2 = N + 6 := by omega
  have t3 : N + 8 - 3 = N + 5 := by omega
  have t4 : N + 8 - 4 = N + 4 := by omega
  have t5 : N + 8 - 5 = N + 3 := by omega
  have t6 : N + 8 - 6 = N + 2 := by omega
  have t7 : N + 8 - 7 = N + 1 := by omega
  have t8 : N + 8 - 8 = N := by omega
  simp only [t1, t2, t3, t4, t5, t6, t7, t8]
  push_cast
  linear_combination h
