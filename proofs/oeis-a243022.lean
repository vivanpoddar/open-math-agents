import OMAStatements.S_oeis_a243022
import Mathlib

namespace OMA.P243022

open PowerSeries

lemma dOfNat (m : ℕ) [m.AtLeastTwo] : derivative ℚ (ofNat(m) : PowerSeries ℚ) = 0 := by
  rw [← Nat.cast_ofNat (R := PowerSeries ℚ)]
  exact Derivation.map_natCast _ _

lemma half (a : PowerSeries ℚ) (h : 2 * a = 0) : a = 0 := by
  have h2 : (2 : PowerSeries ℚ) ≠ 0 := by
    intro h
    have h' := congrArg constantCoeff h
    simp only [map_ofNat, map_zero] at h'
    norm_num at h'
  exact (mul_eq_zero.mp h).resolve_left h2

/-- Differentiating T * T = D. -/
lemma dT_rel (T D D' : PowerSeries ℚ) (hD : derivative ℚ D = D') (h : T * T = D) :
    T * derivative ℚ T + T * derivative ℚ T = D' := by
  have h' := congrArg (derivative ℚ) h
  rw [Derivation.leibniz, hD] at h'
  simp only [smul_eq_mul] at h'
  linear_combination h'

/-- Differentiating A * (W * W) = e0 + e1 * T. -/
lemma dW_rel (A A' W e0 e0' e1 e1' T : PowerSeries ℚ) (hA : derivative ℚ A = A') (h0 : derivative ℚ e0 = e0')
    (h1 : derivative ℚ e1 = e1') (h : A * (W * W) = e0 + e1 * T) :
    A' * (W * W) + A * (W * derivative ℚ W + W * derivative ℚ W) = e0' + e1' * T + e1 * derivative ℚ T := by
  have h' := congrArg (derivative ℚ) h
  simp only [map_add, Derivation.leibniz, smul_eq_mul] at h'
  rw [hA, h0, h1] at h'
  linear_combination h'

/-- Differentiating a relation H = a W + b U. -/
lemma mod_d0 (W U H a b a' b' : PowerSeries ℚ) (ha : derivative ℚ a = a') (hb : derivative ℚ b = b')
    (e0 : H = a * W + b * U) :
    derivative ℚ H = a' * W + a * derivative ℚ W + b' * U + b * derivative ℚ U := by
  have h := congrArg (derivative ℚ) e0
  simp only [map_add, Derivation.leibniz, smul_eq_mul] at h
  rw [ha, hb] at h
  linear_combination h

/-- Differentiating a relation in a two-dimensional module closed under the derivative. -/
lemma mod_d (W U H K K' p q r s a b a' b' : PowerSeries ℚ) (hK : derivative ℚ K = K')
    (ha : derivative ℚ a = a') (hb : derivative ℚ b = b')
    (hW : K * derivative ℚ W = p * W + q * U) (hU : K * derivative ℚ U = r * W + s * U)
    (e1 : K * derivative ℚ H = a * W + b * U) :
    K * (K' * derivative ℚ H + K * derivative ℚ (derivative ℚ H))
      = (a' * K + a * p + b * r) * W + (b' * K + a * q + b * s) * U := by
  have h := congrArg (derivative ℚ) e1
  simp only [map_add, Derivation.leibniz, smul_eq_mul] at h
  rw [hK, ha, hb] at h
  linear_combination K * h + a * hW + b * hU

/-- Differentiating a second-order relation with one extra generator. -/
lemma ord2_d (G T y2 y2' y1 y1' y0 y0' r0 r0' r1 r1' : PowerSeries ℚ) (h2 : derivative ℚ y2 = y2')
    (h1 : derivative ℚ y1 = y1') (h0 : derivative ℚ y0 = y0') (hr0 : derivative ℚ r0 = r0')
    (hr1 : derivative ℚ r1 = r1')
    (h : y2 * derivative ℚ (derivative ℚ G) + y1 * derivative ℚ G + y0 * G = r0 + r1 * T) :
    y2 * derivative ℚ (derivative ℚ (derivative ℚ G)) + (y2' + y1) * derivative ℚ (derivative ℚ G)
      + (y1' + y0) * derivative ℚ G + y0' * G = r0' + r1' * T + r1 * derivative ℚ T := by
  have h' := congrArg (derivative ℚ) h
  simp only [map_add, Derivation.leibniz, smul_eq_mul] at h'
  rw [h2, h1, h0, hr0, hr1] at h'
  linear_combination h'

/-- Differentiating a relation of order at most three. -/
lemma ord3_d (G z0 z0' z1 z1' z2 z2' z3 z3' v v' : PowerSeries ℚ) (h0 : derivative ℚ z0 = z0')
    (h1 : derivative ℚ z1 = z1') (h2 : derivative ℚ z2 = z2') (h3 : derivative ℚ z3 = z3')
    (hv : derivative ℚ v = v')
    (h : z0 * G + z1 * derivative ℚ G + z2 * derivative ℚ (derivative ℚ G)
      + z3 * derivative ℚ (derivative ℚ (derivative ℚ G)) = v) :
    z0' * G + (z0 + z1') * derivative ℚ G + (z1 + z2') * derivative ℚ (derivative ℚ G)
      + (z2 + z3') * derivative ℚ (derivative ℚ (derivative ℚ G))
      + z3 * derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))) = v' := by
  have h' := congrArg (derivative ℚ) h
  simp only [map_add, Derivation.leibniz, smul_eq_mul] at h'
  rw [h0, h1, h2, h3, hv] at h'
  linear_combination h'

lemma coeff_theta (F : PowerSeries ℚ) (k : ℕ) : coeff k (X * derivative ℚ F) = (k : ℚ) * coeff k F := by
  rcases k with _ | k
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

lemma theta2 (G : PowerSeries ℚ) : X * derivative ℚ (X * derivative ℚ G)
    = X * derivative ℚ G + X ^ 2 * derivative ℚ (derivative ℚ G) := by
  rw [Derivation.leibniz, derivative_X]
  simp only [smul_eq_mul]
  ring

lemma theta3 (G : PowerSeries ℚ) : X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))
    = X * derivative ℚ G + 3 * X ^ 2 * derivative ℚ (derivative ℚ G)
      + X ^ 3 * derivative ℚ (derivative ℚ (derivative ℚ G)) := by
  rw [theta2]
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul, nsmul_eq_mul,
    Derivation.map_one_eq_zero, mul_zero, add_zero]
  push_cast
  ring

lemma theta4 (G : PowerSeries ℚ) : X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))
    = X * derivative ℚ G + 7 * X ^ 2 * derivative ℚ (derivative ℚ G)
      + 6 * X ^ 3 * derivative ℚ (derivative ℚ (derivative ℚ G))
      + X ^ 4 * derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))) := by
  rw [theta3]
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul, nsmul_eq_mul,
    Derivation.map_one_eq_zero, mul_zero, add_zero, dOfNat, zero_mul, map_zero]
  push_cast
  ring

lemma dl0 : derivative ℚ (1 - 4 * X ^ 2 : PowerSeries ℚ) = -8 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl1 : derivative ℚ (X : PowerSeries ℚ) = 1 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl2 : derivative ℚ (-2 + X : PowerSeries ℚ) = 1 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl3 : derivative ℚ (2 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl4 : derivative ℚ (-4 * X + 17 * X ^ 2 + 16 * X ^ 3 - 68 * X ^ 4 : PowerSeries ℚ) = -4 + 34 * X + 48 * X ^ 2 - 272 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl5 : derivative ℚ (-1 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl6 : derivative ℚ (-8 * X + 32 * X ^ 3 : PowerSeries ℚ) = -8 + 96 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl7 : derivative ℚ (-8 * X - 12 * X ^ 2 + 68 * X ^ 3 : PowerSeries ℚ) = -8 - 24 * X + 204 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl8 : derivative ℚ (4 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl9 : derivative ℚ (0 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl10 : derivative ℚ (1 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl11 : derivative ℚ (-4 * X : PowerSeries ℚ) = -4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl12 : derivative ℚ (4 * X - 29 * X ^ 2 + 35 * X ^ 3 + 116 * X ^ 4 - 204 * X ^ 5 : PowerSeries ℚ) = 4 - 58 * X + 105 * X ^ 2 + 464 * X ^ 3 - 1020 * X ^ 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl13 : derivative ℚ (-2 + 18 * X - 59 * X ^ 2 + 44 * X ^ 3 : PowerSeries ℚ) = 18 - 118 * X + 132 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl14 : derivative ℚ (-4 + 40 * X - 44 * X ^ 2 : PowerSeries ℚ) = 40 - 88 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl15 : derivative ℚ (1 - 10 * X + 11 * X ^ 2 : PowerSeries ℚ) = -10 + 22 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl16 : derivative ℚ (1 - 8 * X : PowerSeries ℚ) = -8 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl17 : derivative ℚ (8 - 104 * X + 608 * X ^ 2 - 1104 * X ^ 3 : PowerSeries ℚ) = -104 + 1216 * X - 3312 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl18 : derivative ℚ (-2 - 54 * X + 384 * X ^ 2 - 980 * X ^ 3 + 1104 * X ^ 4 : PowerSeries ℚ) = -54 + 768 * X - 2940 * X ^ 2 + 4416 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl19 : derivative ℚ (2 - 24 * X + 142 * X ^ 2 + 272 * X ^ 3 - 3624 * X ^ 4 + 4192 * X ^ 5 + 12096 * X ^ 6 - 19584 * X ^ 7 : PowerSeries ℚ) = -24 + 284 * X + 816 * X ^ 2 - 14496 * X ^ 3 + 20960 * X ^ 4 + 72576 * X ^ 5 - 137088 * X ^ 6 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl20 : derivative ℚ (4 * X - 61 * X ^ 2 + 251 * X ^ 3 + 80 * X ^ 4 - 2200 * X ^ 5 + 2288 * X ^ 6 + 4528 * X ^ 7 - 6528 * X ^ 8 : PowerSeries ℚ) = 4 - 122 * X + 753 * X ^ 2 + 320 * X ^ 3 - 11000 * X ^ 4 + 13728 * X ^ 5 + 31696 * X ^ 6 - 52224 * X ^ 7 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl21 : derivative ℚ (-2 + 26 * X - 152 * X ^ 2 + 276 * X ^ 3 : PowerSeries ℚ) = 26 - 304 * X + 828 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma nz_fu : (2 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_f : (X ^ 2 * (2) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_fu

lemma nz_wu : (2 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_w : (X ^ 1 * (2) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_wu

lemma nz_cu : (48 - 204 * X - 192 * X ^ 2 + 816 * X ^ 3 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_c : (X ^ 3 * (48 - 204 * X - 192 * X ^ 2 + 816 * X ^ 3) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_cu

lemma nz_gu : (-1 + 14 * X - 57 * X ^ 2 + 72 * X ^ 3 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_g : (X ^ 0 * (-1 + 14 * X - 57 * X ^ 2 + 72 * X ^ 3) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_gu

lemma nz_yu : (4 - 32 * X ^ 2 + 64 * X ^ 4 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_y : (X ^ 0 * (4 - 32 * X ^ 2 + 64 * X ^ 4) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_yu

/-- D1 T' = tau T. -/
lemma hT1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X ^ 2) (hW : X * W ^ 2 = X - 2 * (1 - T)) (hG : G * (1 - W) = -(2 * X)) : (1 - 4 * X ^ 2) * derivative ℚ T = (-4 * X) * T := by
  have hT' : T * T = 1 - 4 * X ^ 2 := by linear_combination hT
  have h := dT_rel T (1 - 4 * X ^ 2) (-8 * X) dl0 hT'
  have h2 : 2 * ((1 - 4 * X ^ 2) * derivative ℚ T - (-4 * X) * T) = 0 := by
    linear_combination T * h - 2 * derivative ℚ T * hT
  have := half _ h2
  linear_combination this

lemma hT2 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X ^ 2) (hW : X * W ^ 2 = X - 2 * (1 - T)) (hG : G * (1 - W) = -(2 * X)) : (1 - 4 * X ^ 2) * derivative ℚ (derivative ℚ T)
    = (-4) * T + (4 * X) * derivative ℚ T := by
  have h := congrArg (derivative ℚ) (hT1 T W G hT hW hG)
  rw [Derivation.leibniz, Derivation.leibniz, dl0, dl11] at h
  simp only [smul_eq_mul] at h
  linear_combination h

/-- The derivative of W in the module spanned by W and T W. -/
lemma hW1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X ^ 2) (hW : X * W ^ 2 = X - 2 * (1 - T)) (hG : G * (1 - W) = -(2 * X)) : (-4 * X + 17 * X ^ 2 + 16 * X ^ 3 - 68 * X ^ 4) * derivative ℚ W = (1 - 4 * X ^ 2) * W + (-1 + 8 * X) * (T * W) := by
  have hW' : (X) * (W * W) = (-2 + X) + (2) * T := by linear_combination hW
  have h := dW_rel (X) (1) W (-2 + X) (1) (2) (0) T dl1 dl2 dl3 hW'
  have h1 := hT1 T W G hT hW hG
  have hm : (X ^ 1 * (2)) * ((-4 * X + 17 * X ^ 2 + 16 * X ^ 3 - 68 * X ^ 4) * derivative ℚ W - ((1 - 4 * X ^ 2) * W + (-1 + 8 * X) * (T * W))) = 0 := by
    linear_combination (4 * W + 8 * X * derivative ℚ W - 32 * X ^ 3 * derivative ℚ W) * hT + (-4 * X * W - 4 * X * T * W + 2 * X ^ 2 * W) * h1 + (-2 * X * W - 2 * X * T * W + X ^ 2 * W + 8 * X ^ 3 * W + 8 * X ^ 3 * T * W - 4 * X ^ 4 * W) * h + (2 * W + 2 * T * W + 4 * X * derivative ℚ W - X * W + 4 * X * T * derivative ℚ W - 2 * X ^ 2 * derivative ℚ W - 8 * X ^ 2 * W - 8 * X ^ 2 * T * W - 16 * X ^ 3 * derivative ℚ W + 4 * X ^ 3 * W - 16 * X ^ 3 * T * derivative ℚ W + 8 * X ^ 4 * derivative ℚ W) * hW
  have := (mul_eq_zero.mp hm).resolve_left nz_w
  linear_combination this

lemma hU1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X ^ 2) (hW : X * W ^ 2 = X - 2 * (1 - T)) (hG : G * (1 - W) = -(2 * X)) : (-4 * X + 17 * X ^ 2 + 16 * X ^ 3 - 68 * X ^ 4) * derivative ℚ (T * W) = (-1 + 8 * X + 4 * X ^ 2 - 32 * X ^ 3) * W + (1 + 12 * X ^ 2 - 68 * X ^ 3) * (T * W) := by
  have e : derivative ℚ (T * W) = T * derivative ℚ W + W * derivative ℚ T := by
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
  rw [e]
  linear_combination T * hW1 T W G hT hW hG + (-4 * X + 17 * X ^ 2) * W * hT1 T W G hT hW hG + (-1 + 8 * X) * W * hT

/-- The generating function in the module spanned by 1, T, W and T W. -/
lemma e0 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X ^ 2) (hW : X * W ^ 2 = X - 2 * (1 - T)) (hG : G * (1 - W) = -(2 * X)) : ((4) * G + (1) + (1) * T) = (-1) * W + (-1) * (T * W) := by
  have hm : (X ^ 2 * (2)) * (((4) * G + (1) + (1) * T) - ((-1) * W + (-1) * (T * W))) = 0 := by
    linear_combination (X + X * W + X * T + X * T * W) * hG + (G + T * G) * hW + (2 * G) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_f
  linear_combination this

lemma e1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X ^ 2) (hW : X * W ^ 2 = X - 2 * (1 - T)) (hG : G * (1 - W) = -(2 * X)) : (-4 * X + 17 * X ^ 2 + 16 * X ^ 3 - 68 * X ^ 4) * derivative ℚ ((4) * G + (1) + (1) * T) = (-8 * X + 32 * X ^ 3) * W + (-8 * X - 12 * X ^ 2 + 68 * X ^ 3) * (T * W) := by
  have h := mod_d0 W (T * W) ((4) * G + (1) + (1) * T) (-1) (-1) (0) (0) dl5 dl5 (e0 T W G hT hW hG)
  linear_combination (-4 * X + 17 * X ^ 2 + 16 * X ^ 3 - 68 * X ^ 4) * h + (-1) * hW1 T W G hT hW hG + (-1) * hU1 T W G hT hW hG

lemma e2 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X ^ 2) (hW : X * W ^ 2 = X - 2 * (1 - T)) (hG : G * (1 - W) = -(2 * X)) : (-4 * X + 17 * X ^ 2 + 16 * X ^ 3 - 68 * X ^ 4) * ((-4 + 34 * X + 48 * X ^ 2 - 272 * X ^ 3) * derivative ℚ ((4) * G + (1) + (1) * T) + (-4 * X + 17 * X ^ 2 + 16 * X ^ 3 - 68 * X ^ 4) * derivative ℚ (derivative ℚ ((4) * G + (1) + (1) * T)))
    = (32 * X - 188 * X ^ 2 - 644 * X ^ 3 + 2928 * X ^ 4 + 2064 * X ^ 5 - 8704 * X ^ 6) * W + (32 * X - 116 * X ^ 2 - 1412 * X ^ 3 + 4284 * X ^ 4 + 6528 * X ^ 5 - 18496 * X ^ 6) * (T * W) := by
  have h := mod_d W (T * W) ((4) * G + (1) + (1) * T) (-4 * X + 17 * X ^ 2 + 16 * X ^ 3 - 68 * X ^ 4) (-4 + 34 * X + 48 * X ^ 2 - 272 * X ^ 3) (1 - 4 * X ^ 2) (-1 + 8 * X) (-1 + 8 * X + 4 * X ^ 2 - 32 * X ^ 3) (1 + 12 * X ^ 2 - 68 * X ^ 3)
    (-8 * X + 32 * X ^ 3) (-8 * X - 12 * X ^ 2 + 68 * X ^ 3) (-8 + 96 * X ^ 2) (-8 - 24 * X + 204 * X ^ 2) dl4 dl6 dl7 (hW1 T W G hT hW hG) (hU1 T W G hT hW hG) (e1 T W G hT hW hG)
  linear_combination h

/-- The second-order equation of H. -/
lemma ode2 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X ^ 2) (hW : X * W ^ 2 = X - 2 * (1 - T)) (hG : G * (1 - W) = -(2 * X)) : (4 * X - 29 * X ^ 2 + 35 * X ^ 3 + 116 * X ^ 4 - 204 * X ^ 5) * derivative ℚ (derivative ℚ ((4) * G + (1) + (1) * T)) + (-2 + 18 * X - 59 * X ^ 2 + 44 * X ^ 3) * derivative ℚ ((4) * G + (1) + (1) * T)
    + (-4 + 40 * X - 44 * X ^ 2) * ((4) * G + (1) + (1) * T) = 0 := by
  have hm : (X ^ 3 * (48 - 204 * X - 192 * X ^ 2 + 816 * X ^ 3)) * ((4 * X - 29 * X ^ 2 + 35 * X ^ 3 + 116 * X ^ 4 - 204 * X ^ 5) * derivative ℚ (derivative ℚ ((4) * G + (1) + (1) * T)) + (-2 + 18 * X - 59 * X ^ 2 + 44 * X ^ 3) * derivative ℚ ((4) * G + (1) + (1) * T)
      + (-4 + 40 * X - 44 * X ^ 2) * ((4) * G + (1) + (1) * T)) = 0 := by
    linear_combination (-192 * X ^ 3 + 2736 * X ^ 4 - 9504 * X ^ 5 - 1968 * X ^ 6 + 41088 * X ^ 7 - 35904 * X ^ 8) * e0 T W G hT hW hG + (72 * X ^ 2 - 768 * X ^ 3 + 1356 * X ^ 4 + 4464 * X ^ 5 - 9792 * X ^ 6) * e1 T W G hT hW hG + (12 * X ^ 2 - 36 * X ^ 3) * e2 T W G hT hW hG
  exact (mul_eq_zero.mp hm).resolve_left nz_c

lemma dH_eq (T G : PowerSeries ℚ) : derivative ℚ ((4) * G + (1) + (1) * T)
    = (0) * G + (4) * derivative ℚ G + (0) + (1) * derivative ℚ T := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma ddH_eq (T G : PowerSeries ℚ) : derivative ℚ (derivative ℚ ((4) * G + (1) + (1) * T))
    = (0) * G + (0) * derivative ℚ G + (4) * derivative ℚ (derivative ℚ G)
      + (0) + (1) * derivative ℚ (derivative ℚ T) := by
  rw [dH_eq]
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

/-- Second-order equation for G with the generator T on the right. -/
lemma hY (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X ^ 2) (hW : X * W ^ 2 = X - 2 * (1 - T)) (hG : G * (1 - W) = -(2 * X)) : (4 * X - 29 * X ^ 2 + 35 * X ^ 3 + 116 * X ^ 4 - 204 * X ^ 5) * derivative ℚ (derivative ℚ G) + (-2 + 18 * X - 59 * X ^ 2 + 44 * X ^ 3) * derivative ℚ G + (-4 + 40 * X - 44 * X ^ 2) * G
    = (1 - 10 * X + 11 * X ^ 2) + (1 - 8 * X) * T := by
  have h := ode2 T W G hT hW hG
  rw [ddH_eq, dH_eq] at h
  have hm : (X ^ 0 * (4 - 32 * X ^ 2 + 64 * X ^ 4)) * ((4 * X - 29 * X ^ 2 + 35 * X ^ 3 + 116 * X ^ 4 - 204 * X ^ 5) * derivative ℚ (derivative ℚ G) + (-2 + 18 * X - 59 * X ^ 2 + 44 * X ^ 3) * derivative ℚ G + (-4 + 40 * X - 44 * X ^ 2) * G
      - ((1 - 10 * X + 11 * X ^ 2) + (1 - 8 * X) * T)) = 0 := by
    linear_combination (1 - 8 * X ^ 2 + 16 * X ^ 4) * h + (-4 * X + 29 * X ^ 2 - 19 * X ^ 3 - 232 * X ^ 4 + 344 * X ^ 5 + 464 * X ^ 6 - 816 * X ^ 7) * hT2 T W G hT hW hG + (2 - 18 * X + 35 * X ^ 2 + 144 * X ^ 3 - 376 * X ^ 4 - 288 * X ^ 5 + 816 * X ^ 6) * hT1 T W G hT hW hG
  have := (mul_eq_zero.mp hm).resolve_left nz_y
  linear_combination this

/-- The derived differential equation of G. -/
lemma hZ (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X ^ 2) (hW : X * W ^ 2 = X - 2 * (1 - T)) (hG : G * (1 - W) = -(2 * X)) : (8 - 104 * X + 608 * X ^ 2 - 1104 * X ^ 3) * G + (-2 - 54 * X + 384 * X ^ 2 - 980 * X ^ 3 + 1104 * X ^ 4) * derivative ℚ G + (2 - 24 * X + 142 * X ^ 2 + 272 * X ^ 3 - 3624 * X ^ 4 + 4192 * X ^ 5 + 12096 * X ^ 6 - 19584 * X ^ 7) * derivative ℚ (derivative ℚ G) + (4 * X - 61 * X ^ 2 + 251 * X ^ 3 + 80 * X ^ 4 - 2200 * X ^ 5 + 2288 * X ^ 6 + 4528 * X ^ 7 - 6528 * X ^ 8) * derivative ℚ (derivative ℚ (derivative ℚ G)) = -2 + 26 * X - 152 * X ^ 2 + 276 * X ^ 3 := by
  have h := hY T W G hT hW hG
  have h' := ord2_d G T (4 * X - 29 * X ^ 2 + 35 * X ^ 3 + 116 * X ^ 4 - 204 * X ^ 5) (4 - 58 * X + 105 * X ^ 2 + 464 * X ^ 3 - 1020 * X ^ 4) (-2 + 18 * X - 59 * X ^ 2 + 44 * X ^ 3) (18 - 118 * X + 132 * X ^ 2) (-4 + 40 * X - 44 * X ^ 2) (40 - 88 * X)
    (1 - 10 * X + 11 * X ^ 2) (-10 + 22 * X) (1 - 8 * X) (-8) dl12 dl13 dl14 dl15 dl16 h
  linear_combination (1 - 8 * X - 4 * X ^ 2 + 32 * X ^ 3) * h' + (8 + 4 * X - 64 * X ^ 2) * h + (1 - 16 * X + 64 * X ^ 2) * hT1 T W G hT hW hG

/-- The differential equation in the form of the stated recurrence. -/
lemma hT3 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X ^ 2) (hW : X * W ^ 2 = X - 2 * (1 - T)) (hG : G * (1 - W) = -(2 * X)) : (-16 * X ^ 2 - 368 * X ^ 3) * G + (4 * X ^ 2 - 108 * X ^ 3 + 368 * X ^ 4) * derivative ℚ G + (-4 * X ^ 2 - 96 * X ^ 3 - 364 * X ^ 4 + 5076 * X ^ 5 + 2480 * X ^ 6 - 22848 * X ^ 7) * derivative ℚ (derivative ℚ G) + (22 * X ^ 3 - 306 * X ^ 4 - 656 * X ^ 5 + 4488 * X ^ 6 + 2272 * X ^ 7 - 13056 * X ^ 8) * derivative ℚ (derivative ℚ (derivative ℚ G)) + (20 * X ^ 4 - 85 * X ^ 5 - 160 * X ^ 6 + 680 * X ^ 7 + 320 * X ^ 8 - 1360 * X ^ 9) * derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))) - (4 * X ^ 2 + 92 * X ^ 3) = 0 := by
  have h0 := hZ T W G hT hW hG
  have hp : (8 - 104 * X + 608 * X ^ 2 - 1104 * X ^ 3) * G + (-2 - 54 * X + 384 * X ^ 2 - 980 * X ^ 3 + 1104 * X ^ 4) * derivative ℚ G + (2 - 24 * X + 142 * X ^ 2 + 272 * X ^ 3 - 3624 * X ^ 4 + 4192 * X ^ 5 + 12096 * X ^ 6 - 19584 * X ^ 7) * derivative ℚ (derivative ℚ G) + (4 * X - 61 * X ^ 2 + 251 * X ^ 3 + 80 * X ^ 4 - 2200 * X ^ 5 + 2288 * X ^ 6 + 4528 * X ^ 7 - 6528 * X ^ 8) * derivative ℚ (derivative ℚ (derivative ℚ G)) = -2 + 26 * X - 152 * X ^ 2 + 276 * X ^ 3 := by linear_combination h0
  have h1 := ord3_d G (8 - 104 * X + 608 * X ^ 2 - 1104 * X ^ 3) (-104 + 1216 * X - 3312 * X ^ 2) (-2 - 54 * X + 384 * X ^ 2 - 980 * X ^ 3 + 1104 * X ^ 4) (-54 + 768 * X - 2940 * X ^ 2 + 4416 * X ^ 3) (2 - 24 * X + 142 * X ^ 2 + 272 * X ^ 3 - 3624 * X ^ 4 + 4192 * X ^ 5 + 12096 * X ^ 6 - 19584 * X ^ 7) (-24 + 284 * X + 816 * X ^ 2 - 14496 * X ^ 3 + 20960 * X ^ 4 + 72576 * X ^ 5 - 137088 * X ^ 6) (4 * X - 61 * X ^ 2 + 251 * X ^ 3 + 80 * X ^ 4 - 2200 * X ^ 5 + 2288 * X ^ 6 + 4528 * X ^ 7 - 6528 * X ^ 8) (4 - 122 * X + 753 * X ^ 2 + 320 * X ^ 3 - 11000 * X ^ 4 + 13728 * X ^ 5 + 31696 * X ^ 6 - 52224 * X ^ 7) (-2 + 26 * X - 152 * X ^ 2 + 276 * X ^ 3) (26 - 304 * X + 828 * X ^ 2) dl17 dl18 dl19 dl20 dl21 hp
  have hm : (X ^ 0 * (-1 + 14 * X - 57 * X ^ 2 + 72 * X ^ 3)) * ((-16 * X ^ 2 - 368 * X ^ 3) * G + (4 * X ^ 2 - 108 * X ^ 3 + 368 * X ^ 4) * derivative ℚ G + (-4 * X ^ 2 - 96 * X ^ 3 - 364 * X ^ 4 + 5076 * X ^ 5 + 2480 * X ^ 6 - 22848 * X ^ 7) * derivative ℚ (derivative ℚ G) + (22 * X ^ 3 - 306 * X ^ 4 - 656 * X ^ 5 + 4488 * X ^ 6 + 2272 * X ^ 7 - 13056 * X ^ 8) * derivative ℚ (derivative ℚ (derivative ℚ G)) + (20 * X ^ 4 - 85 * X ^ 5 - 160 * X ^ 6 + 680 * X ^ 7 + 320 * X ^ 8 - 1360 * X ^ 9) * derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))) - (4 * X ^ 2 + 92 * X ^ 3)) = 0 := by
    linear_combination (2 * X ^ 2 - 21 * X ^ 3) * h0 + (-5 * X ^ 3 + 15 * X ^ 4) * h1
  exact (mul_eq_zero.mp hm).resolve_left nz_g

lemma hTC (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X ^ 2) (hW : X * W ^ 2 = X - 2 * (1 - T)) (hG : G * (1 - W) = -(2 * X)) : C (-16 : ℚ) * (X ^ 2 * (G)) + C (-368 : ℚ) * (X ^ 3 * (G)) + C (-72 : ℚ) * (X ^ 0 * (X * derivative ℚ G)) + C (-2 : ℚ) * (X ^ 1 * (X * derivative ℚ G)) + C (-96 : ℚ) * (X ^ 2 * (X * derivative ℚ G)) + C (188 : ℚ) * (X ^ 3 * (X * derivative ℚ G)) + C (144 : ℚ) * (X ^ 4 * (X * derivative ℚ G)) + C (4896 : ℚ) * (X ^ 5 * (X * derivative ℚ G)) + C (150 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) + C (-113 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) + C (-156 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) + C (-908 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ G))) + C (-816 : ℚ) * (X ^ 4 * (X * derivative ℚ (X * derivative ℚ G))) + C (1360 : ℚ) * (X ^ 5 * (X * derivative ℚ (X * derivative ℚ G))) + C (-98 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (204 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (304 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (408 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (352 : ℚ) * (X ^ 4 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (-4896 : ℚ) * (X ^ 5 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (20 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) + C (-85 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) + C (-160 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) + C (680 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) + C (320 : ℚ) * (X ^ 4 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) + C (-1360 : ℚ) * (X ^ 5 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) - (C (4 : ℚ) * X ^ 2 + C (92 : ℚ) * X ^ 3) = 0 := by
  have h := hT3 T W G hT hW hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h + (150 - 113 * X - 156 * X ^ 2 - 908 * X ^ 3 - 816 * X ^ 4 + 1360 * X ^ 5) * theta2 G + (-98 + 204 * X + 304 * X ^ 2 + 408 * X ^ 3 + 352 * X ^ 4 - 4896 * X ^ 5) * theta3 G + (20 - 85 * X - 160 * X ^ 2 + 680 * X ^ 3 + 320 * X ^ 4 - 1360 * X ^ 5) * theta4 G

lemma hrec (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X ^ 2) (hW : X * W ^ 2 = X - 2 * (1 - T)) (hG : G * (1 - W) = -(2 * X)) (N : ℕ) : ((-72) * ((N : ℚ) + 5) ^ 1 + (150) * ((N : ℚ) + 5) ^ 2 + (-98) * ((N : ℚ) + 5) ^ 3 + (20) * ((N : ℚ) + 5) ^ 4) * coeff (N + 5) G + ((-400) * ((N : ℚ) + 5) ^ 0 + (1176) * ((N : ℚ) + 5) ^ 1 + (-1235) * ((N : ℚ) + 5) ^ 2 + (544) * ((N : ℚ) + 5) ^ 3 + (-85) * ((N : ℚ) + 5) ^ 4) * coeff (N + 4) G + ((-5440) * ((N : ℚ) + 5) ^ 0 + (9296) * ((N : ℚ) + 5) ^ 1 + (-5820) * ((N : ℚ) + 5) ^ 2 + (1584) * ((N : ℚ) + 5) ^ 3 + (-160) * ((N : ℚ) + 5) ^ 4) * coeff (N + 3) G + ((34960) * ((N : ℚ) + 5) ^ 0 + (-56788) * ((N : ℚ) + 5) ^ 1 + (32140) * ((N : ℚ) + 5) ^ 2 + (-7752) * ((N : ℚ) + 5) ^ 3 + (680) * ((N : ℚ) + 5) ^ 4) * coeff (N + 2) G + ((45760) * ((N : ℚ) + 5) ^ 0 + (-58352) * ((N : ℚ) + 5) ^ 1 + (25680) * ((N : ℚ) + 5) ^ 2 + (-4768) * ((N : ℚ) + 5) ^ 3 + (320) * ((N : ℚ) + 5) ^ 4) * coeff (N + 1) G + ((-228480) * ((N : ℚ) + 5) ^ 0 + (304096) * ((N : ℚ) + 5) ^ 1 + (-129200) * ((N : ℚ) + 5) ^ 2 + (22304) * ((N : ℚ) + 5) ^ 3 + (-1360) * ((N : ℚ) + 5) ^ 4) * coeff (N + 0) G = 0 := by
  have h := congrArg (coeff (N + 5)) (hTC T W G hT hW hG)
  have e2_0 : coeff (N + 5) (X ^ 2 * (G)) = ((N : ℚ) + 3) ^ 0 * coeff (N + 3) G := by
    rw [show N + 5 = N + 3 + 2 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e3_0 : coeff (N + 5) (X ^ 3 * (G)) = ((N : ℚ) + 2) ^ 0 * coeff (N + 2) G := by
    rw [show N + 5 = N + 2 + 3 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e0_1 : coeff (N + 5) (X ^ 0 * (X * derivative ℚ G)) = ((N : ℚ) + 5) ^ 1 * coeff (N + 5) G := by
    rw [show N + 5 = N + 5 + 0 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e1_1 : coeff (N + 5) (X ^ 1 * (X * derivative ℚ G)) = ((N : ℚ) + 4) ^ 1 * coeff (N + 4) G := by
    rw [show N + 5 = N + 4 + 1 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e2_1 : coeff (N + 5) (X ^ 2 * (X * derivative ℚ G)) = ((N : ℚ) + 3) ^ 1 * coeff (N + 3) G := by
    rw [show N + 5 = N + 3 + 2 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e3_1 : coeff (N + 5) (X ^ 3 * (X * derivative ℚ G)) = ((N : ℚ) + 2) ^ 1 * coeff (N + 2) G := by
    rw [show N + 5 = N + 2 + 3 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e4_1 : coeff (N + 5) (X ^ 4 * (X * derivative ℚ G)) = ((N : ℚ) + 1) ^ 1 * coeff (N + 1) G := by
    rw [show N + 5 = N + 1 + 4 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e5_1 : coeff (N + 5) (X ^ 5 * (X * derivative ℚ G)) = ((N : ℚ) + 0) ^ 1 * coeff (N + 0) G := by
    rw [show N + 5 = N + 0 + 5 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e0_2 : coeff (N + 5) (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 5) ^ 2 * coeff (N + 5) G := by
    rw [show N + 5 = N + 5 + 0 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e1_2 : coeff (N + 5) (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 4) ^ 2 * coeff (N + 4) G := by
    rw [show N + 5 = N + 4 + 1 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e2_2 : coeff (N + 5) (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 3) ^ 2 * coeff (N + 3) G := by
    rw [show N + 5 = N + 3 + 2 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e3_2 : coeff (N + 5) (X ^ 3 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 2) ^ 2 * coeff (N + 2) G := by
    rw [show N + 5 = N + 2 + 3 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e4_2 : coeff (N + 5) (X ^ 4 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 1) ^ 2 * coeff (N + 1) G := by
    rw [show N + 5 = N + 1 + 4 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e5_2 : coeff (N + 5) (X ^ 5 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 0) ^ 2 * coeff (N + 0) G := by
    rw [show N + 5 = N + 0 + 5 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e0_3 : coeff (N + 5) (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 5) ^ 3 * coeff (N + 5) G := by
    rw [show N + 5 = N + 5 + 0 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e1_3 : coeff (N + 5) (X ^ 1 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 4) ^ 3 * coeff (N + 4) G := by
    rw [show N + 5 = N + 4 + 1 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e2_3 : coeff (N + 5) (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 3) ^ 3 * coeff (N + 3) G := by
    rw [show N + 5 = N + 3 + 2 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e3_3 : coeff (N + 5) (X ^ 3 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 2) ^ 3 * coeff (N + 2) G := by
    rw [show N + 5 = N + 2 + 3 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e4_3 : coeff (N + 5) (X ^ 4 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 1) ^ 3 * coeff (N + 1) G := by
    rw [show N + 5 = N + 1 + 4 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e5_3 : coeff (N + 5) (X ^ 5 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 0) ^ 3 * coeff (N + 0) G := by
    rw [show N + 5 = N + 0 + 5 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e0_4 : coeff (N + 5) (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) = ((N : ℚ) + 5) ^ 4 * coeff (N + 5) G := by
    rw [show N + 5 = N + 5 + 0 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e1_4 : coeff (N + 5) (X ^ 1 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) = ((N : ℚ) + 4) ^ 4 * coeff (N + 4) G := by
    rw [show N + 5 = N + 4 + 1 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e2_4 : coeff (N + 5) (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) = ((N : ℚ) + 3) ^ 4 * coeff (N + 3) G := by
    rw [show N + 5 = N + 3 + 2 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e3_4 : coeff (N + 5) (X ^ 3 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) = ((N : ℚ) + 2) ^ 4 * coeff (N + 2) G := by
    rw [show N + 5 = N + 2 + 3 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e4_4 : coeff (N + 5) (X ^ 4 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) = ((N : ℚ) + 1) ^ 4 * coeff (N + 1) G := by
    rw [show N + 5 = N + 1 + 4 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e5_4 : coeff (N + 5) (X ^ 5 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) = ((N : ℚ) + 0) ^ 4 * coeff (N + 0) G := by
    rw [show N + 5 = N + 0 + 5 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have s2 : coeff (N + 5) (X ^ 2 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s3 : coeff (N + 5) (X ^ 3 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [map_add, map_sub, coeff_C_mul, e2_0, e3_0, e0_1, e1_1, e2_1, e3_1, e4_1, e5_1, e0_2, e1_2, e2_2, e3_2, e4_2, e5_2, e0_3, e1_3, e2_3, e3_3, e4_3, e5_3, e0_4, e1_4, e2_4, e3_4, e4_4, e5_4, s2, s3, map_zero, mul_zero, sub_zero, add_zero] at h
  linear_combination h

end OMA.P243022

theorem OMA.solution : type_of% @OMA.S_oeis_a243022.main := by
  intro T W G hT _ hW _ hG _ n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 5 := ⟨n - 5, by omega⟩
  have h := OMA.P243022.hrec T W G hT hW hG N
  have t1 : N + 5 - 1 = N + 4 := by omega
  have t2 : N + 5 - 2 = N + 3 := by omega
  have t3 : N + 5 - 3 = N + 2 := by omega
  have t4 : N + 5 - 4 = N + 1 := by omega
  have t5 : N + 5 - 5 = N + 0 := by omega
  simp only [t1, t2, t3, t4, t5]
  push_cast
  linear_combination h
