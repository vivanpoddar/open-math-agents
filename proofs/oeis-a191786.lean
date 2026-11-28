import OMAStatements.S_oeis_a191786
import Mathlib

namespace OMA.P191786

open PowerSeries OMA.S_oeis_a191786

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
noncomputable def F : PowerSeries ℚ := ((-1 - X + 3 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5) + (1 + X + X ^ 2) * S) * (2 - 2 * X - 2 * X ^ 2 - 2 * X ^ 3 : PowerSeries ℚ)⁻¹

lemma hD0 : constantCoeff (2 - 2 * X - 2 * X ^ 2 - 2 * X ^ 3 : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hF : (2 - 2 * X - 2 * X ^ 2 - 2 * X ^ 3) * F = (-1 - X + 3 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5) + (1 + X + X ^ 2) * S := by
  unfold F
  rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ hD0, mul_one]

lemma a_eq (j : ℕ) : a j = coeff (j + 3) F := by
  unfold a F
  congr 1
  try ring


lemma hconj : constantCoeff ((-1 - X + 3 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5) - (1 + X + X ^ 2) * S : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hFX : F = X ^ 3 * ((-4 - 4 * X + 16 * X ^ 3 + 24 * X ^ 4 + 24 * X ^ 5 + 12 * X ^ 6 + 4 * X ^ 7) * ((-1 - X + 3 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5) - (1 + X + X ^ 2) * S : PowerSeries ℚ)⁻¹ * (2 - 2 * X - 2 * X ^ 2 - 2 * X ^ 3 : PowerSeries ℚ)⁻¹) := by
  have h1 := PowerSeries.mul_inv_cancel _ hconj
  have h2 := hS
  unfold F
  unfold R at h2
  have key : ((-1 - X + 3 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5) + (1 + X + X ^ 2) * S) = X ^ 3 * ((-4 - 4 * X + 16 * X ^ 3 + 24 * X ^ 4 + 24 * X ^ 5 + 12 * X ^ 6 + 4 * X ^ 7) * ((-1 - X + 3 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5) - (1 + X + X ^ 2) * S : PowerSeries ℚ)⁻¹) := by
    linear_combination (-((-1 - X + 3 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5) + (1 + X + X ^ 2) * S)) * h1
      + (-((1 + X + X ^ 2 : PowerSeries ℚ) ^ 2) * ((-1 - X + 3 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5) - (1 + X + X ^ 2) * S : PowerSeries ℚ)⁻¹) * h2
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

lemma hG : X ^ 3 * (2 - 2 * X - 2 * X ^ 2 - 2 * X ^ 3) * G = (-1 - X + 3 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5) + (1 + X + X ^ 2) * S := by
  have e : X ^ 3 * (2 - 2 * X - 2 * X ^ 2 - 2 * X ^ 3) * G = (2 - 2 * X - 2 * X ^ 2 - 2 * X ^ 3) * (X ^ 3 * G) := by ring
  rw [e, hGF]
  exact hF

lemma dP : derivative ℚ (-1 - X + 3 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 : PowerSeries ℚ) = -1 + 9 * X ^ 2 + 12 * X ^ 3 + 10 * X ^ 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dQ : derivative ℚ (1 + X + X ^ 2 : PowerSeries ℚ) = 1 + 2 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dDl : derivative ℚ (1 - 2 * X ^ 2 - 3 * X ^ 4 : PowerSeries ℚ) = -4 * X - 12 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dD : derivative ℚ (X ^ 3 * (2 - 2 * X - 2 * X ^ 2 - 2 * X ^ 3) : PowerSeries ℚ) = 6 * X ^ 2 - 8 * X ^ 3 - 10 * X ^ 4 - 12 * X ^ 5 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring


lemma hE0 : (4 * X ^ 3 - 12 * X ^ 5 - 12 * X ^ 6 - 12 * X ^ 7 + 20 * X ^ 8 + 28 * X ^ 9 + 44 * X ^ 10 + 24 * X ^ 11 + 12 * X ^ 12) * derivative ℚ G + (12 * X ^ 2 - 8 * X ^ 3 - 44 * X ^ 4 - 32 * X ^ 5 + 4 * X ^ 6 + 80 * X ^ 7 + 108 * X ^ 8 + 96 * X ^ 9 + 48 * X ^ 10 + 24 * X ^ 11) * G = 12 * X ^ 2 + 8 * X ^ 3 - 12 * X ^ 4 - 56 * X ^ 5 - 80 * X ^ 6 - 72 * X ^ 7 - 52 * X ^ 8 - 24 * X ^ 9 - 12 * X ^ 10 := by
  have h := ode S R (X ^ 3 * (2 - 2 * X - 2 * X ^ 2 - 2 * X ^ 3)) (-1 - X + 3 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5) (1 + X + X ^ 2) G hS hG
  rw [dP, dQ, dD] at h
  unfold R at h
  rw [dDl] at h
  linear_combination h

lemma hE1 : (4 * X ^ 3 - 12 * X ^ 5 - 12 * X ^ 6 - 12 * X ^ 7 + 20 * X ^ 8 + 28 * X ^ 9 + 44 * X ^ 10 + 24 * X ^ 11 + 12 * X ^ 12) * derivative ℚ (derivative ℚ G) + (24 * X ^ 2 - 8 * X ^ 3 - 104 * X ^ 4 - 104 * X ^ 5 - 80 * X ^ 6 + 240 * X ^ 7 + 360 * X ^ 8 + 536 * X ^ 9 + 312 * X ^ 10 + 168 * X ^ 11) * derivative ℚ G + (24 * X - 24 * X ^ 2 - 176 * X ^ 3 - 160 * X ^ 4 + 24 * X ^ 5 + 560 * X ^ 6 + 864 * X ^ 7 + 864 * X ^ 8 + 480 * X ^ 9 + 264 * X ^ 10) * G
    = 24 * X + 24 * X ^ 2 - 48 * X ^ 3 - 280 * X ^ 4 - 480 * X ^ 5 - 504 * X ^ 6 - 416 * X ^ 7 - 216 * X ^ 8 - 120 * X ^ 9 := by
  have h := congrArg (derivative ℚ) hE0
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero] at h
  push_cast at h
  linear_combination h


lemma hu : (4 - 12 * X ^ 2 - 12 * X ^ 3 - 12 * X ^ 4 + 20 * X ^ 5 + 28 * X ^ 6 + 44 * X ^ 7 + 24 * X ^ 8 + 12 * X ^ 9 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma hT : (-13 * X ^ 2 - 13 * X ^ 3 + 65 * X ^ 4 + 65 * X ^ 5 - 13 * X ^ 6 - 39 * X ^ 7 - 169 * X ^ 8 - 117 * X ^ 9 - 78 * X ^ 10) * derivative ℚ (derivative ℚ G) + (18 * X - 20 * X ^ 2 + 104 * X ^ 3 + 258 * X ^ 4 - 98 * X ^ 5 - 324 * X ^ 6 - 996 * X ^ 7 - 810 * X ^ 8 - 708 * X ^ 9) * derivative ℚ G + (210 - 96 * X - 698 * X ^ 2 + 282 * X ^ 3 + 450 * X ^ 4 - 660 * X ^ 5 - 1086 * X ^ 6 - 918 * X ^ 7 - 948 * X ^ 8) * G - (210 + 132 * X - 374 * X ^ 2 - 264 * X ^ 3 + 306 * X ^ 4 + 428 * X ^ 5 + 342 * X ^ 6 + 396 * X ^ 7) = 0 := by
  have hc : (X ^ 3 * (4 - 12 * X ^ 2 - 12 * X ^ 3 - 12 * X ^ 4 + 20 * X ^ 5 + 28 * X ^ 6 + 44 * X ^ 7 + 24 * X ^ 8 + 12 * X ^ 9) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu
  have hm : (X ^ 3 * (4 - 12 * X ^ 2 - 12 * X ^ 3 - 12 * X ^ 4 + 20 * X ^ 5 + 28 * X ^ 6 + 44 * X ^ 7 + 24 * X ^ 8 + 12 * X ^ 9)) ^ 2 * ((-13 * X ^ 2 - 13 * X ^ 3 + 65 * X ^ 4 + 65 * X ^ 5 - 13 * X ^ 6 - 39 * X ^ 7 - 169 * X ^ 8 - 117 * X ^ 9 - 78 * X ^ 10) * derivative ℚ (derivative ℚ G) + (18 * X - 20 * X ^ 2 + 104 * X ^ 3 + 258 * X ^ 4 - 98 * X ^ 5 - 324 * X ^ 6 - 996 * X ^ 7 - 810 * X ^ 8 - 708 * X ^ 9) * derivative ℚ G + (210 - 96 * X - 698 * X ^ 2 + 282 * X ^ 3 + 450 * X ^ 4 - 660 * X ^ 5 - 1086 * X ^ 6 - 918 * X ^ 7 - 948 * X ^ 8) * G - (210 + 132 * X - 374 * X ^ 2 - 264 * X ^ 3 + 306 * X ^ 4 + 428 * X ^ 5 + 342 * X ^ 6 + 396 * X ^ 7)) = 0 := by
    linear_combination (384 * X ^ 4 + 128 * X ^ 5 - 2816 * X ^ 6 - 2688 * X ^ 7 + 3584 * X ^ 8 + 11392 * X ^ 9 + 15104 * X ^ 10 - 1664 * X ^ 11 - 27904 * X ^ 12 - 47232 * X ^ 13 - 38144 * X ^ 14 + 5248 * X ^ 15 + 47616 * X ^ 16 + 76160 * X ^ 17 + 66816 * X ^ 18 + 44160 * X ^ 19 + 17280 * X ^ 20 + 4608 * X ^ 21) * hE0 + (-52 * X ^ 5 - 52 * X ^ 6 + 416 * X ^ 7 + 572 * X ^ 8 - 520 * X ^ 9 - 1820 * X ^ 10 - 2704 * X ^ 11 - 260 * X ^ 12 + 4576 * X ^ 13 + 7852 * X ^ 14 + 7488 * X ^ 15 - 364 * X ^ 16 - 7384 * X ^ 17 - 13364 * X ^ 18 - 11856 * X ^ 19 - 8268 * X ^ 20 - 3276 * X ^ 21 - 936 * X ^ 22) * hE1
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


lemma hTC : C (-13 : ℚ) * (X ^ 2 * dn 2 (PowerSeries.mk a))
      + C (-13 : ℚ) * (X ^ 3 * dn 2 (PowerSeries.mk a))
      + C (65 : ℚ) * (X ^ 4 * dn 2 (PowerSeries.mk a))
      + C (65 : ℚ) * (X ^ 5 * dn 2 (PowerSeries.mk a))
      + C (-13 : ℚ) * (X ^ 6 * dn 2 (PowerSeries.mk a))
      + C (-39 : ℚ) * (X ^ 7 * dn 2 (PowerSeries.mk a))
      + C (-169 : ℚ) * (X ^ 8 * dn 2 (PowerSeries.mk a))
      + C (-117 : ℚ) * (X ^ 9 * dn 2 (PowerSeries.mk a))
      + C (-78 : ℚ) * (X ^ 10 * dn 2 (PowerSeries.mk a))
      + C (18 : ℚ) * (X ^ 1 * dn 1 (PowerSeries.mk a))
      + C (-20 : ℚ) * (X ^ 2 * dn 1 (PowerSeries.mk a))
      + C (104 : ℚ) * (X ^ 3 * dn 1 (PowerSeries.mk a))
      + C (258 : ℚ) * (X ^ 4 * dn 1 (PowerSeries.mk a))
      + C (-98 : ℚ) * (X ^ 5 * dn 1 (PowerSeries.mk a))
      + C (-324 : ℚ) * (X ^ 6 * dn 1 (PowerSeries.mk a))
      + C (-996 : ℚ) * (X ^ 7 * dn 1 (PowerSeries.mk a))
      + C (-810 : ℚ) * (X ^ 8 * dn 1 (PowerSeries.mk a))
      + C (-708 : ℚ) * (X ^ 9 * dn 1 (PowerSeries.mk a))
      + C (210 : ℚ) * (X ^ 0 * dn 0 (PowerSeries.mk a))
      + C (-96 : ℚ) * (X ^ 1 * dn 0 (PowerSeries.mk a))
      + C (-698 : ℚ) * (X ^ 2 * dn 0 (PowerSeries.mk a))
      + C (282 : ℚ) * (X ^ 3 * dn 0 (PowerSeries.mk a))
      + C (450 : ℚ) * (X ^ 4 * dn 0 (PowerSeries.mk a))
      + C (-660 : ℚ) * (X ^ 5 * dn 0 (PowerSeries.mk a))
      + C (-1086 : ℚ) * (X ^ 6 * dn 0 (PowerSeries.mk a))
      + C (-918 : ℚ) * (X ^ 7 * dn 0 (PowerSeries.mk a))
      + C (-948 : ℚ) * (X ^ 8 * dn 0 (PowerSeries.mk a))
      - (C (210 : ℚ) * X ^ 0 + C (132 : ℚ) * X ^ 1 + C (-374 : ℚ) * X ^ 2 + C (-264 : ℚ) * X ^ 3
        + C (306 : ℚ) * X ^ 4 + C (428 : ℚ) * X ^ 5 + C (342 : ℚ) * X ^ 6
        + C (396 : ℚ) * X ^ 7) = 0 := by
  have h := hT
  simp only [dn0, dn1, dn2, dn3]
  simp only [map_ofNat, map_neg, map_one]
  linear_combination h


lemma hrec (N : ℕ) :
    (-13 * ((N : ℚ) + 8) ^ 2 + 31 * ((N : ℚ) + 8) + 210) * a (N + 8)
      + (-13 * ((N : ℚ) + 8) ^ 2 + 19 * ((N : ℚ) + 8) - 102) * a (N + 7)
      + (65 * ((N : ℚ) + 8) ^ 2 - 221 * ((N : ℚ) + 8) - 516) * a (N + 6)
      + (65 * ((N : ℚ) + 8) ^ 2 - 197 * ((N : ℚ) + 8) + 288) * a (N + 5)
      + (-13 * ((N : ℚ) + 8) ^ 2 + 19 * ((N : ℚ) + 8) + 582) * a (N + 4)
      + (-39 * ((N : ℚ) + 8) ^ 2 + 105 * ((N : ℚ) + 8) - 210) * a (N + 3)
      + (-169 * ((N : ℚ) + 8) ^ 2 + 1201 * ((N : ℚ) + 8) - 2208) * a (N + 2)
      + (-117 * ((N : ℚ) + 8) ^ 2 + 945 * ((N : ℚ) + 8) - 1800) * a (N + 1)
      + (-78 * ((N : ℚ) + 8) ^ 2 + 618 * ((N : ℚ) + 8) - 900) * a N = 0 := by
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
  have e5_0 := coeff_term a 5 0 5 (N + 8) rfl (by omega)
  have e6_0 := coeff_term a 6 0 6 (N + 8) rfl (by omega)
  have e7_0 := coeff_term a 7 0 7 (N + 8) rfl (by omega)
  have e8_0 := coeff_term a 8 0 8 (N + 8) rfl (by omega)
  have s0 : coeff (N + 8) (X ^ 0 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s1 : coeff (N + 8) (X ^ 1 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s2 : coeff (N + 8) (X ^ 2 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s3 : coeff (N + 8) (X ^ 3 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s4 : coeff (N + 8) (X ^ 4 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s5 : coeff (N + 8) (X ^ 5 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s6 : coeff (N + 8) (X ^ 6 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s7 : coeff (N + 8) (X ^ 7 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have t1 : N + 8 - 1 = N + 7 := by omega
  have t2 : N + 8 - 2 = N + 6 := by omega
  have t3 : N + 8 - 3 = N + 5 := by omega
  have t4 : N + 8 - 4 = N + 4 := by omega
  have t5 : N + 8 - 5 = N + 3 := by omega
  have t6 : N + 8 - 6 = N + 2 := by omega
  have t7 : N + 8 - 7 = N + 1 := by omega
  have t8 : N + 8 - 8 = N := by omega
  simp only [LinearMap.map_add, LinearMap.map_sub, coeff_C_mul, e0_2, e1_2, e2_2, e3_2, e4_2, e5_2, e6_2, e7_2, e8_2, e0_1, e1_1, e2_1, e3_1, e4_1, e5_1, e6_1, e7_1, e8_1, e0_0, e1_0, e2_0, e3_0, e4_0, e5_0, e6_0, e7_0, e8_0, s0, s1, s2, s3, s4, s5, s6, s7, LinearMap.map_zero,
    mul_zero, sub_zero, add_zero] at h
  simp only [t1, t2, t3, t4, t5, t6, t7, t8, Nat.sub_zero, df1, df2, df3, Nat.descFactorial_zero, Nat.cast_one,
    mul_one] at h
  push_cast at h
  linear_combination h

end OMA.P191786

theorem OMA.solution : type_of% @OMA.S_oeis_a191786.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 8 := ⟨n - 8, by omega⟩
  have h := OMA.P191786.hrec N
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
