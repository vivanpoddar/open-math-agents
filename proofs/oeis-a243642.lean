import OMAStatements.S_oeis_a243642
import Mathlib

namespace OMA.P243642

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

lemma dl0 : derivative ℚ (1 - 4 * X : PowerSeries ℚ) = -4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl1 : derivative ℚ (4 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl2 : derivative ℚ (-6 - 4 * X : PowerSeries ℚ) = -4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl3 : derivative ℚ (10 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl4 : derivative ℚ (-8 + 88 * X - 222 * X ^ 2 - 8 * X ^ 3 : PowerSeries ℚ) = 88 - 444 * X - 24 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl5 : derivative ℚ (-1 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl6 : derivative ℚ (-24 + 100 * X - 16 * X ^ 2 : PowerSeries ℚ) = 100 - 32 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl7 : derivative ℚ (-40 + 172 * X + 8 * X ^ 2 : PowerSeries ℚ) = 172 + 16 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl8 : derivative ℚ (0 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl9 : derivative ℚ (1 + 2 * X : PowerSeries ℚ) = 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl10 : derivative ℚ (2 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl11 : derivative ℚ (-2 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl12 : derivative ℚ (8 - 124 * X + 606 * X ^ 2 - 859 * X ^ 3 - 369 * X ^ 4 - 12 * X ^ 5 : PowerSeries ℚ) = -124 + 1212 * X - 2577 * X ^ 2 - 1476 * X ^ 3 - 60 * X ^ 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl13 : derivative ℚ (-8 + 48 * X - 186 * X ^ 2 + 315 * X ^ 3 + 6 * X ^ 4 : PowerSeries ℚ) = 48 - 372 * X + 945 * X ^ 2 + 24 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl14 : derivative ℚ (48 - 72 * X - 300 * X ^ 2 - 6 * X ^ 3 : PowerSeries ℚ) = -72 - 600 * X - 18 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl15 : derivative ℚ (-8 - 30 * X + 204 * X ^ 2 - 6 * X ^ 3 : PowerSeries ℚ) = -30 + 408 * X - 18 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl16 : derivative ℚ (-8 - 34 * X + 12 * X ^ 2 : PowerSeries ℚ) = -34 + 24 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma nz_fu : (16 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_f : (X ^ 1 * (16) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_fu

lemma nz_wu : (64 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_w : (X ^ 0 * (64) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_wu

lemma nz_cu : (128 - 1408 * X + 3552 * X ^ 2 + 128 * X ^ 3 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_c : (X ^ 0 * (128 - 1408 * X + 3552 * X ^ 2 + 128 * X ^ 3) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_cu

lemma nz_gu : (-4 + 18 * X + 6 * X ^ 2 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_g : (X ^ 0 * (-4 + 18 * X + 6 * X ^ 2) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_gu

lemma nz_yu : (4 - 32 * X + 64 * X ^ 2 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_y : (X ^ 0 * (4 - 32 * X + 64 * X ^ 2) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_yu

/-- D1 T' = tau T. -/
lemma hT1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : 4 * W ^ 2 = 10 * T - 4 * X - 6) (hG : G * ((1 - T) - 2 * W + 2) = -(8 * X)) : (1 - 4 * X) * derivative ℚ T = (-2) * T := by
  have hT' : T * T = 1 - 4 * X := by linear_combination hT
  have h := dT_rel T (1 - 4 * X) (-4) dl0 hT'
  have h2 : 2 * ((1 - 4 * X) * derivative ℚ T - (-2) * T) = 0 := by
    linear_combination T * h - 2 * derivative ℚ T * hT
  have := half _ h2
  linear_combination this

lemma hT2 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : 4 * W ^ 2 = 10 * T - 4 * X - 6) (hG : G * ((1 - T) - 2 * W + 2) = -(8 * X)) : (1 - 4 * X) * derivative ℚ (derivative ℚ T)
    = (0) * T + (2) * derivative ℚ T := by
  have h := congrArg (derivative ℚ) (hT1 T W G hT hW hG)
  rw [Derivation.leibniz, Derivation.leibniz, dl0, dl11] at h
  simp only [smul_eq_mul] at h
  linear_combination h

/-- The derivative of W in the module spanned by W and T W. -/
lemma hW1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : 4 * W ^ 2 = 10 * T - 4 * X - 6) (hG : G * ((1 - T) - 2 * W + 2) = -(8 * X)) : (-8 + 88 * X - 222 * X ^ 2 - 8 * X ^ 3) * derivative ℚ W = (14 - 55 * X - 4 * X ^ 2) * W + (10 - 5 * X) * (T * W) := by
  have hW' : (4) * (W * W) = (-6 - 4 * X) + (10) * T := by linear_combination hW
  have h := dW_rel (4) (0) W (-6 - 4 * X) (-4) (10) (0) T dl1 dl2 dl3 hW'
  have h1 := hT1 T W G hT hW hG
  have hm : (X ^ 0 * (64)) * ((-8 + 88 * X - 222 * X ^ 2 - 8 * X ^ 3) * derivative ℚ W - ((14 - 55 * X - 4 * X ^ 2) * W + (10 - 5 * X) * (T * W))) = 0 := by
    linear_combination (800 * derivative ℚ W + 800 * W - 3200 * X * derivative ℚ W) * hT + (-240 * W - 400 * T * W - 160 * X * W) * h1 + (-24 * W - 40 * T * W + 80 * X * W + 160 * X * T * W + 64 * X ^ 2 * W) * h + (48 * derivative ℚ W + 80 * T * derivative ℚ W - 160 * X * derivative ℚ W - 320 * X * T * derivative ℚ W - 128 * X ^ 2 * derivative ℚ W) * hW
  have := (mul_eq_zero.mp hm).resolve_left nz_w
  linear_combination this

lemma hU1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : 4 * W ^ 2 = 10 * T - 4 * X - 6) (hG : G * ((1 - T) - 2 * W + 2) = -(8 * X)) : (-8 + 88 * X - 222 * X ^ 2 - 8 * X ^ 3) * derivative ℚ (T * W) = (10 - 45 * X + 20 * X ^ 2) * W + (30 - 167 * X - 8 * X ^ 2) * (T * W) := by
  have e : derivative ℚ (T * W) = T * derivative ℚ W + W * derivative ℚ T := by
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
  rw [e]
  linear_combination T * hW1 T W G hT hW hG + (-8 + 56 * X + 2 * X ^ 2) * W * hT1 T W G hT hW hG + (10 - 5 * X) * W * hT

/-- The generating function in the module spanned by 1, T, W and T W. -/
lemma e0 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : 4 * W ^ 2 = 10 * T - 4 * X - 6) (hG : G * ((1 - T) - 2 * W + 2) = -(8 * X)) : ((4) * G + (1 + 2 * X) + (1) * T) = (-1) * W + (-1) * (T * W) := by
  have hm : (X ^ 1 * (16)) * (((4) * G + (1 + 2 * X) + (1) * T) - ((-1) * W + (-1) * (T * W))) = 0 := by
    linear_combination (2 + 2 * W + 2 * T + 2 * T * W + 4 * X) * hG + (G + T * G) * hW + (12 * G + 2 * W * G) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_f
  linear_combination this

lemma e1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : 4 * W ^ 2 = 10 * T - 4 * X - 6) (hG : G * ((1 - T) - 2 * W + 2) = -(8 * X)) : (-8 + 88 * X - 222 * X ^ 2 - 8 * X ^ 3) * derivative ℚ ((4) * G + (1 + 2 * X) + (1) * T) = (-24 + 100 * X - 16 * X ^ 2) * W + (-40 + 172 * X + 8 * X ^ 2) * (T * W) := by
  have h := mod_d0 W (T * W) ((4) * G + (1 + 2 * X) + (1) * T) (-1) (-1) (0) (0) dl5 dl5 (e0 T W G hT hW hG)
  linear_combination (-8 + 88 * X - 222 * X ^ 2 - 8 * X ^ 3) * h + (-1) * hW1 T W G hT hW hG + (-1) * hU1 T W G hT hW hG

lemma e2 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : 4 * W ^ 2 = 10 * T - 4 * X - 6) (hG : G * ((1 - T) - 2 * W + 2) = -(8 * X)) : (-8 + 88 * X - 222 * X ^ 2 - 8 * X ^ 3) * ((88 - 444 * X - 24 * X ^ 2) * derivative ℚ ((4) * G + (1 + 2 * X) + (1) * T) + (-8 + 88 * X - 222 * X ^ 2 - 8 * X ^ 3) * derivative ℚ (derivative ℚ ((4) * G + (1 + 2 * X) + (1) * T)))
    = (-1536 + 15296 * X - 39104 * X ^ 2 + 9864 * X ^ 3 + 480 * X ^ 4) * W + (-2816 + 27968 * X - 65600 * X ^ 2 - 7560 * X ^ 3 - 192 * X ^ 4) * (T * W) := by
  have h := mod_d W (T * W) ((4) * G + (1 + 2 * X) + (1) * T) (-8 + 88 * X - 222 * X ^ 2 - 8 * X ^ 3) (88 - 444 * X - 24 * X ^ 2) (14 - 55 * X - 4 * X ^ 2) (10 - 5 * X) (10 - 45 * X + 20 * X ^ 2) (30 - 167 * X - 8 * X ^ 2)
    (-24 + 100 * X - 16 * X ^ 2) (-40 + 172 * X + 8 * X ^ 2) (100 - 32 * X) (172 + 16 * X) dl4 dl6 dl7 (hW1 T W G hT hW hG) (hU1 T W G hT hW hG) (e1 T W G hT hW hG)
  linear_combination h

/-- The second-order equation of H. -/
lemma ode2 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : 4 * W ^ 2 = 10 * T - 4 * X - 6) (hG : G * ((1 - T) - 2 * W + 2) = -(8 * X)) : (8 - 124 * X + 606 * X ^ 2 - 859 * X ^ 3 - 369 * X ^ 4 - 12 * X ^ 5) * derivative ℚ (derivative ℚ ((4) * G + (1 + 2 * X) + (1) * T)) + (-8 + 48 * X - 186 * X ^ 2 + 315 * X ^ 3 + 6 * X ^ 4) * derivative ℚ ((4) * G + (1 + 2 * X) + (1) * T)
    + (48 - 72 * X - 300 * X ^ 2 - 6 * X ^ 3) * ((4) * G + (1 + 2 * X) + (1) * T) = 0 := by
  have hm : (X ^ 0 * (128 - 1408 * X + 3552 * X ^ 2 + 128 * X ^ 3)) * ((8 - 124 * X + 606 * X ^ 2 - 859 * X ^ 3 - 369 * X ^ 4 - 12 * X ^ 5) * derivative ℚ (derivative ℚ ((4) * G + (1 + 2 * X) + (1) * T)) + (-8 + 48 * X - 186 * X ^ 2 + 315 * X ^ 3 + 6 * X ^ 4) * derivative ℚ ((4) * G + (1 + 2 * X) + (1) * T)
      + (48 - 72 * X - 300 * X ^ 2 - 6 * X ^ 3) * ((4) * G + (1 + 2 * X) + (1) * T)) = 0 := by
    linear_combination (6144 - 76800 * X + 233472 * X ^ 2 + 172032 * X ^ 3 - 1066368 * X ^ 4 - 59712 * X ^ 5 - 768 * X ^ 6) * e0 T W G hT hW hG + (-1280 + 12672 * X - 26496 * X ^ 2 - 17424 * X ^ 3 - 672 * X ^ 4) * e1 T W G hT hW hG + (16 - 72 * X - 24 * X ^ 2) * e2 T W G hT hW hG
  exact (mul_eq_zero.mp hm).resolve_left nz_c

lemma dH_eq (T G : PowerSeries ℚ) : derivative ℚ ((4) * G + (1 + 2 * X) + (1) * T)
    = (0) * G + (4) * derivative ℚ G + (2) + (1) * derivative ℚ T := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma ddH_eq (T G : PowerSeries ℚ) : derivative ℚ (derivative ℚ ((4) * G + (1 + 2 * X) + (1) * T))
    = (0) * G + (0) * derivative ℚ G + (4) * derivative ℚ (derivative ℚ G)
      + (0) + (1) * derivative ℚ (derivative ℚ T) := by
  rw [dH_eq]
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

/-- Second-order equation for G with the generator T on the right. -/
lemma hY (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : 4 * W ^ 2 = 10 * T - 4 * X - 6) (hG : G * ((1 - T) - 2 * W + 2) = -(8 * X)) : (8 - 124 * X + 606 * X ^ 2 - 859 * X ^ 3 - 369 * X ^ 4 - 12 * X ^ 5) * derivative ℚ (derivative ℚ G) + (-8 + 48 * X - 186 * X ^ 2 + 315 * X ^ 3 + 6 * X ^ 4) * derivative ℚ G + (48 - 72 * X - 300 * X ^ 2 - 6 * X ^ 3) * G
    = (-8 - 30 * X + 204 * X ^ 2 - 6 * X ^ 3) + (-8 - 34 * X + 12 * X ^ 2) * T := by
  have h := ode2 T W G hT hW hG
  rw [ddH_eq, dH_eq] at h
  have hm : (X ^ 0 * (4 - 32 * X + 64 * X ^ 2)) * ((8 - 124 * X + 606 * X ^ 2 - 859 * X ^ 3 - 369 * X ^ 4 - 12 * X ^ 5) * derivative ℚ (derivative ℚ G) + (-8 + 48 * X - 186 * X ^ 2 + 315 * X ^ 3 + 6 * X ^ 4) * derivative ℚ G + (48 - 72 * X - 300 * X ^ 2 - 6 * X ^ 3) * G
      - ((-8 - 30 * X + 204 * X ^ 2 - 6 * X ^ 3) + (-8 - 34 * X + 12 * X ^ 2) * T)) = 0 := by
    linear_combination (1 - 8 * X + 16 * X ^ 2) * h + (-8 + 156 * X - 1102 * X ^ 2 + 3283 * X ^ 3 - 3067 * X ^ 4 - 1464 * X ^ 5 - 48 * X ^ 6) * hT2 T W G hT hW hG + (-8 + 168 * X - 834 * X ^ 2 + 659 * X ^ 3 + 1992 * X ^ 4 + 48 * X ^ 5) * hT1 T W G hT hW hG
  have := (mul_eq_zero.mp hm).resolve_left nz_y
  linear_combination this

/-- The derived differential equation of G. -/
lemma hZ (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : 4 * W ^ 2 = 10 * T - 4 * X - 6) (hG : G * ((1 - T) - 2 * W + 2) = -(8 * X)) : (1440 - 7296 * X + 7464 * X ^ 2 - 25656 * X ^ 3 - 8496 * X ^ 4 + 144 * X ^ 5) * G + (-912 + 6048 * X - 5316 * X ^ 2 - 17916 * X ^ 3 + 22704 * X ^ 4 + 8136 * X ^ 5 - 144 * X ^ 6) * derivative ℚ G + (1200 - 13872 * X + 40188 * X ^ 2 + 39120 * X ^ 3 - 204720 * X ^ 4 - 58260 * X ^ 5 + 6192 * X ^ 6 + 1152 * X ^ 7) * derivative ℚ (derivative ℚ G) + (-64 + 976 * X - 3416 * X ^ 2 - 13076 * X ^ 3 + 100310 * X ^ 4 - 155386 * X ^ 5 - 13356 * X ^ 6 + 15936 * X ^ 7 + 576 * X ^ 8) * derivative ℚ (derivative ℚ (derivative ℚ G)) = 96 - 1920 * X + 4440 * X ^ 2 + 11640 * X ^ 3 + 3600 * X ^ 4 + 144 * X ^ 5 := by
  have h := hY T W G hT hW hG
  have h' := ord2_d G T (8 - 124 * X + 606 * X ^ 2 - 859 * X ^ 3 - 369 * X ^ 4 - 12 * X ^ 5) (-124 + 1212 * X - 2577 * X ^ 2 - 1476 * X ^ 3 - 60 * X ^ 4) (-8 + 48 * X - 186 * X ^ 2 + 315 * X ^ 3 + 6 * X ^ 4) (48 - 372 * X + 945 * X ^ 2 + 24 * X ^ 3) (48 - 72 * X - 300 * X ^ 2 - 6 * X ^ 3) (-72 - 600 * X - 18 * X ^ 2)
    (-8 - 30 * X + 204 * X ^ 2 - 6 * X ^ 3) (-30 + 408 * X - 18 * X ^ 2) (-8 - 34 * X + 12 * X ^ 2) (-34 + 24 * X) dl12 dl13 dl14 dl15 dl16 h
  linear_combination (-8 - 2 * X + 148 * X ^ 2 - 48 * X ^ 3) * h' + (18 - 228 * X + 120 * X ^ 2) * h + (64 + 544 * X + 964 * X ^ 2 - 816 * X ^ 3 + 144 * X ^ 4) * hT1 T W G hT hW hG

/-- The differential equation in the form of the stated recurrence. -/
lemma hT3 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : 4 * W ^ 2 = 10 * T - 4 * X - 6) (hG : G * ((1 - T) - 2 * W + 2) = -(8 * X)) : (-360 * X ^ 3 + 204 * X ^ 4 - 1488 * X ^ 5 + 24 * X ^ 6) * G + (228 * X ^ 3 - 486 * X ^ 4 - 516 * X ^ 5 + 1428 * X ^ 6 - 24 * X ^ 7) * derivative ℚ G + (-300 * X ^ 3 + 2118 * X ^ 4 - 966 * X ^ 5 - 10950 * X ^ 6 + 456 * X ^ 7 + 192 * X ^ 8) * derivative ℚ (derivative ℚ G) + (16 * X ^ 3 - 172 * X ^ 4 + 104 * X ^ 5 + 3479 * X ^ 6 - 9266 * X ^ 7 + 2368 * X ^ 8 + 96 * X ^ 9) * derivative ℚ (derivative ℚ (derivative ℚ G)) - (-24 * X ^ 3 + 372 * X ^ 4 + 528 * X ^ 5 + 24 * X ^ 6) = 0 := by
  have h0 := hZ T W G hT hW hG
  have hm : (X ^ 0 * (-4 + 18 * X + 6 * X ^ 2)) * ((-360 * X ^ 3 + 204 * X ^ 4 - 1488 * X ^ 5 + 24 * X ^ 6) * G + (228 * X ^ 3 - 486 * X ^ 4 - 516 * X ^ 5 + 1428 * X ^ 6 - 24 * X ^ 7) * derivative ℚ G + (-300 * X ^ 3 + 2118 * X ^ 4 - 966 * X ^ 5 - 10950 * X ^ 6 + 456 * X ^ 7 + 192 * X ^ 8) * derivative ℚ (derivative ℚ G) + (16 * X ^ 3 - 172 * X ^ 4 + 104 * X ^ 5 + 3479 * X ^ 6 - 9266 * X ^ 7 + 2368 * X ^ 8 + 96 * X ^ 9) * derivative ℚ (derivative ℚ (derivative ℚ G)) - (-24 * X ^ 3 + 372 * X ^ 4 + 528 * X ^ 5 + 24 * X ^ 6)) = 0 := by
    linear_combination (X ^ 3) * h0
  exact (mul_eq_zero.mp hm).resolve_left nz_g

lemma hTC (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : 4 * W ^ 2 = 10 * T - 4 * X - 6) (hG : G * ((1 - T) - 2 * W + 2) = -(8 * X)) : C (-360 : ℚ) * (X ^ 3 * (G)) + C (204 : ℚ) * (X ^ 4 * (G)) + C (-1488 : ℚ) * (X ^ 5 * (G)) + C (24 : ℚ) * (X ^ 6 * (G)) + C (32 : ℚ) * (X ^ 0 * (X * derivative ℚ G)) + C (-44 : ℚ) * (X ^ 1 * (X * derivative ℚ G)) + C (-1682 : ℚ) * (X ^ 2 * (X * derivative ℚ G)) + C (7438 : ℚ) * (X ^ 3 * (X * derivative ℚ G)) + C (-8098 : ℚ) * (X ^ 4 * (X * derivative ℚ G)) + C (5708 : ℚ) * (X ^ 5 * (X * derivative ℚ G)) + C (-24 : ℚ) * (X ^ 6 * (X * derivative ℚ G)) + C (-48 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) + C (216 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) + C (1806 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) + C (-11403 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ G))) + C (16848 : ℚ) * (X ^ 4 * (X * derivative ℚ (X * derivative ℚ G))) + C (-6648 : ℚ) * (X ^ 5 * (X * derivative ℚ (X * derivative ℚ G))) + C (-96 : ℚ) * (X ^ 6 * (X * derivative ℚ (X * derivative ℚ G))) + C (16 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (-172 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (104 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (3479 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (-9266 : ℚ) * (X ^ 4 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (2368 : ℚ) * (X ^ 5 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (96 : ℚ) * (X ^ 6 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) - (C (-24 : ℚ) * X ^ 3 + C (372 : ℚ) * X ^ 4 + C (528 : ℚ) * X ^ 5 + C (24 : ℚ) * X ^ 6) = 0 := by
  have h := hT3 T W G hT hW hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h + (-48 + 216 * X + 1806 * X ^ 2 - 11403 * X ^ 3 + 16848 * X ^ 4 - 6648 * X ^ 5 - 96 * X ^ 6) * theta2 G + (16 - 172 * X + 104 * X ^ 2 + 3479 * X ^ 3 - 9266 * X ^ 4 + 2368 * X ^ 5 + 96 * X ^ 6) * theta3 G

lemma hrec (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : 4 * W ^ 2 = 10 * T - 4 * X - 6) (hG : G * ((1 - T) - 2 * W + 2) = -(8 * X)) (N : ℕ) : ((32) * ((N : ℚ) + 7) ^ 1 + (-48) * ((N : ℚ) + 7) ^ 2 + (16) * ((N : ℚ) + 7) ^ 3) * coeff (N + 7) G + ((432) * ((N : ℚ) + 7) ^ 0 + (-992) * ((N : ℚ) + 7) ^ 1 + (732) * ((N : ℚ) + 7) ^ 2 + (-172) * ((N : ℚ) + 7) ^ 3) * coeff (N + 6) G + ((9756) * ((N : ℚ) + 7) ^ 0 + (-7658) * ((N : ℚ) + 7) ^ 1 + (1182) * ((N : ℚ) + 7) ^ 2 + (104) * ((N : ℚ) + 7) ^ 3) * coeff (N + 5) G + ((-219234) * ((N : ℚ) + 7) ^ 0 + (169789) * ((N : ℚ) + 7) ^ 1 + (-42714) * ((N : ℚ) + 7) ^ 2 + (3479) * ((N : ℚ) + 7) ^ 3) * coeff (N + 4) G + ((895188) * ((N : ℚ) + 7) ^ 0 + (-587650) * ((N : ℚ) + 7) ^ 1 + (128040) * ((N : ℚ) + 7) ^ 2 + (-9266) * ((N : ℚ) + 7) ^ 3) * coeff (N + 3) G + ((-492228) * ((N : ℚ) + 7) ^ 0 + (249788) * ((N : ℚ) + 7) ^ 1 + (-42168) * ((N : ℚ) + 7) ^ 2 + (2368) * ((N : ℚ) + 7) ^ 3) * coeff (N + 2) G + ((-24024) * ((N : ℚ) + 7) ^ 0 + (11496) * ((N : ℚ) + 7) ^ 1 + (-1824) * ((N : ℚ) + 7) ^ 2 + (96) * ((N : ℚ) + 7) ^ 3) * coeff (N + 1) G = 0 := by
  have h := congrArg (coeff (N + 7)) (hTC T W G hT hW hG)
  have e3_0 : coeff (N + 7) (X ^ 3 * (G)) = ((N : ℚ) + 4) ^ 0 * coeff (N + 4) G := by
    rw [show N + 7 = N + 4 + 3 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e4_0 : coeff (N + 7) (X ^ 4 * (G)) = ((N : ℚ) + 3) ^ 0 * coeff (N + 3) G := by
    rw [show N + 7 = N + 3 + 4 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e5_0 : coeff (N + 7) (X ^ 5 * (G)) = ((N : ℚ) + 2) ^ 0 * coeff (N + 2) G := by
    rw [show N + 7 = N + 2 + 5 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e6_0 : coeff (N + 7) (X ^ 6 * (G)) = ((N : ℚ) + 1) ^ 0 * coeff (N + 1) G := by
    rw [show N + 7 = N + 1 + 6 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e0_1 : coeff (N + 7) (X ^ 0 * (X * derivative ℚ G)) = ((N : ℚ) + 7) ^ 1 * coeff (N + 7) G := by
    rw [show N + 7 = N + 7 + 0 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e1_1 : coeff (N + 7) (X ^ 1 * (X * derivative ℚ G)) = ((N : ℚ) + 6) ^ 1 * coeff (N + 6) G := by
    rw [show N + 7 = N + 6 + 1 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e2_1 : coeff (N + 7) (X ^ 2 * (X * derivative ℚ G)) = ((N : ℚ) + 5) ^ 1 * coeff (N + 5) G := by
    rw [show N + 7 = N + 5 + 2 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e3_1 : coeff (N + 7) (X ^ 3 * (X * derivative ℚ G)) = ((N : ℚ) + 4) ^ 1 * coeff (N + 4) G := by
    rw [show N + 7 = N + 4 + 3 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e4_1 : coeff (N + 7) (X ^ 4 * (X * derivative ℚ G)) = ((N : ℚ) + 3) ^ 1 * coeff (N + 3) G := by
    rw [show N + 7 = N + 3 + 4 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e5_1 : coeff (N + 7) (X ^ 5 * (X * derivative ℚ G)) = ((N : ℚ) + 2) ^ 1 * coeff (N + 2) G := by
    rw [show N + 7 = N + 2 + 5 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e6_1 : coeff (N + 7) (X ^ 6 * (X * derivative ℚ G)) = ((N : ℚ) + 1) ^ 1 * coeff (N + 1) G := by
    rw [show N + 7 = N + 1 + 6 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e0_2 : coeff (N + 7) (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 7) ^ 2 * coeff (N + 7) G := by
    rw [show N + 7 = N + 7 + 0 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e1_2 : coeff (N + 7) (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 6) ^ 2 * coeff (N + 6) G := by
    rw [show N + 7 = N + 6 + 1 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e2_2 : coeff (N + 7) (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 5) ^ 2 * coeff (N + 5) G := by
    rw [show N + 7 = N + 5 + 2 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e3_2 : coeff (N + 7) (X ^ 3 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 4) ^ 2 * coeff (N + 4) G := by
    rw [show N + 7 = N + 4 + 3 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e4_2 : coeff (N + 7) (X ^ 4 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 3) ^ 2 * coeff (N + 3) G := by
    rw [show N + 7 = N + 3 + 4 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e5_2 : coeff (N + 7) (X ^ 5 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 2) ^ 2 * coeff (N + 2) G := by
    rw [show N + 7 = N + 2 + 5 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e6_2 : coeff (N + 7) (X ^ 6 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 1) ^ 2 * coeff (N + 1) G := by
    rw [show N + 7 = N + 1 + 6 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e0_3 : coeff (N + 7) (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 7) ^ 3 * coeff (N + 7) G := by
    rw [show N + 7 = N + 7 + 0 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e1_3 : coeff (N + 7) (X ^ 1 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 6) ^ 3 * coeff (N + 6) G := by
    rw [show N + 7 = N + 6 + 1 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e2_3 : coeff (N + 7) (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 5) ^ 3 * coeff (N + 5) G := by
    rw [show N + 7 = N + 5 + 2 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e3_3 : coeff (N + 7) (X ^ 3 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 4) ^ 3 * coeff (N + 4) G := by
    rw [show N + 7 = N + 4 + 3 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e4_3 : coeff (N + 7) (X ^ 4 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 3) ^ 3 * coeff (N + 3) G := by
    rw [show N + 7 = N + 3 + 4 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e5_3 : coeff (N + 7) (X ^ 5 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 2) ^ 3 * coeff (N + 2) G := by
    rw [show N + 7 = N + 2 + 5 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e6_3 : coeff (N + 7) (X ^ 6 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 1) ^ 3 * coeff (N + 1) G := by
    rw [show N + 7 = N + 1 + 6 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have s3 : coeff (N + 7) (X ^ 3 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s4 : coeff (N + 7) (X ^ 4 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s5 : coeff (N + 7) (X ^ 5 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s6 : coeff (N + 7) (X ^ 6 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [map_add, map_sub, coeff_C_mul, e3_0, e4_0, e5_0, e6_0, e0_1, e1_1, e2_1, e3_1, e4_1, e5_1, e6_1, e0_2, e1_2, e2_2, e3_2, e4_2, e5_2, e6_2, e0_3, e1_3, e2_3, e3_3, e4_3, e5_3, e6_3, s3, s4, s5, s6, map_zero, mul_zero, sub_zero, add_zero] at h
  linear_combination h

end OMA.P243642

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a243642.main := by
  intro T W G hT _ hW0 _ hG _ n hn
  have hW : 4 * W ^ 2 = 10 * T - 4 * X - 6 := by linear_combination hW0 + hT
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 7 := ⟨n - 7, by omega⟩
  have h := OMA.P243642.hrec T W G hT hW hG N
  have t1 : N + 7 - 1 = N + 6 := by omega
  have t2 : N + 7 - 2 = N + 5 := by omega
  have t3 : N + 7 - 3 = N + 4 := by omega
  have t4 : N + 7 - 4 = N + 3 := by omega
  have t5 : N + 7 - 5 = N + 2 := by omega
  have t6 : N + 7 - 6 = N + 1 := by omega
  simp only [t1, t2, t3, t4, t5, t6]
  push_cast
  linear_combination h
