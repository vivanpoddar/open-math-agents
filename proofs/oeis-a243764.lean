import OMAStatements.S_oeis_a243764
import Mathlib

namespace OMA.P243764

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

lemma dl1 : derivative ℚ (1 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl2 : derivative ℚ (-3 + 8 * X : PowerSeries ℚ) = 8 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl3 : derivative ℚ (4 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl4 : derivative ℚ (-7 + 44 * X - 256 * X ^ 3 : PowerSeries ℚ) = 44 - 768 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl5 : derivative ℚ (-1 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl6 : derivative ℚ (-64 * X + 256 * X ^ 2 : PowerSeries ℚ) = -64 + 512 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl7 : derivative ℚ (-14 - 16 * X + 256 * X ^ 2 : PowerSeries ℚ) = -16 + 512 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl8 : derivative ℚ (0 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl9 : derivative ℚ (-2 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl10 : derivative ℚ (49 - 476 * X + 1056 * X ^ 2 + 1792 * X ^ 3 - 6144 * X ^ 4 : PowerSeries ℚ) = -476 + 2112 * X + 5376 * X ^ 2 - 24576 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl11 : derivative ℚ (14 - 528 * X + 2688 * X ^ 2 - 3072 * X ^ 3 : PowerSeries ℚ) = -528 + 5376 * X - 9216 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl12 : derivative ℚ (504 - 2880 * X + 3072 * X ^ 2 : PowerSeries ℚ) = -2880 + 6144 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl13 : derivative ℚ (-126 + 720 * X - 768 * X ^ 2 : PowerSeries ℚ) = 720 - 1536 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl14 : derivative ℚ (-70 + 400 * X - 768 * X ^ 2 : PowerSeries ℚ) = 400 - 1536 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma nz_fu : (4 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_f : (X ^ 2 * (4) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_fu

lemma nz_wu : (2 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_w : (X ^ 0 * (2) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_wu

lemma nz_cu : (14 - 88 * X + 512 * X ^ 3 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_c : (X ^ 0 * (14 - 88 * X + 512 * X ^ 3) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_cu

lemma nz_gu : (-14 + 48 * X : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_g : (X ^ 0 * (-14 + 48 * X) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_gu

lemma nz_yu : (4 - 32 * X + 64 * X ^ 2 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_y : (X ^ 0 * (4 - 32 * X + 64 * X ^ 2) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_yu

/-- D1 T' = tau T. -/
lemma hT1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 8 * X + 4 * T - 3) (hG : G * (W - 1) = -((2 * T - 2) * X)) : (1 - 4 * X) * derivative ℚ T = (-2) * T := by
  have hT' : T * T = 1 - 4 * X := by linear_combination hT
  have h := dT_rel T (1 - 4 * X) (-4) dl0 hT'
  have h2 : 2 * ((1 - 4 * X) * derivative ℚ T - (-2) * T) = 0 := by
    linear_combination T * h - 2 * derivative ℚ T * hT
  have := half _ h2
  linear_combination this

lemma hT2 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 8 * X + 4 * T - 3) (hG : G * (W - 1) = -((2 * T - 2) * X)) : (1 - 4 * X) * derivative ℚ (derivative ℚ T)
    = (0) * T + (2) * derivative ℚ T := by
  have h := congrArg (derivative ℚ) (hT1 T W G hT hW hG)
  rw [Derivation.leibniz, Derivation.leibniz, dl0, dl9] at h
  simp only [smul_eq_mul] at h
  linear_combination h

/-- The derivative of W in the module spanned by W and T W. -/
lemma hW1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 8 * X + 4 * T - 3) (hG : G * (W - 1) = -((2 * T - 2) * X)) : (-7 + 44 * X - 256 * X ^ 3) * derivative ℚ W = (4 + 16 * X - 128 * X ^ 2) * W + (-4 + 32 * X) * (T * W) := by
  have hW' : (1) * (W * W) = (-3 + 8 * X) + (4) * T := by linear_combination hW
  have h := dW_rel (1) (0) W (-3 + 8 * X) (8) (4) (0) T dl1 dl2 dl3 hW'
  have h1 := hT1 T W G hT hW hG
  have hm : (X ^ 0 * (2)) * ((-7 + 44 * X - 256 * X ^ 3) * derivative ℚ W - ((4 + 16 * X - 128 * X ^ 2) * W + (-4 + 32 * X) * (T * W))) = 0 := by
    linear_combination (32 * derivative ℚ W + 32 * W - 128 * X * derivative ℚ W) * hT + (-12 * W - 16 * T * W + 32 * X * W) * h1 + (-3 * W - 4 * T * W + 20 * X * W + 16 * X * T * W - 32 * X ^ 2 * W) * h + (6 * derivative ℚ W + 8 * T * derivative ℚ W - 40 * X * derivative ℚ W - 32 * X * T * derivative ℚ W + 64 * X ^ 2 * derivative ℚ W) * hW
  have := (mul_eq_zero.mp hm).resolve_left nz_w
  linear_combination this

lemma hU1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 8 * X + 4 * T - 3) (hG : G * (W - 1) = -((2 * T - 2) * X)) : (-7 + 44 * X - 256 * X ^ 3) * derivative ℚ (T * W) = (-4 + 48 * X - 128 * X ^ 2) * W + (18 - 16 * X - 256 * X ^ 2) * (T * W) := by
  have e : derivative ℚ (T * W) = T * derivative ℚ W + W * derivative ℚ T := by
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
  rw [e]
  linear_combination T * hW1 T W G hT hW hG + (-7 + 16 * X + 64 * X ^ 2) * W * hT1 T W G hT hW hG + (-4 + 32 * X) * W * hT

/-- The generating function in the module spanned by 1, T, W and T W. -/
lemma e0 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 8 * X + 4 * T - 3) (hG : G * (W - 1) = -((2 * T - 2) * X)) : ((4) * G + (1) + (1) * T) = (-1) * W + (-1) * (T * W) := by
  have hm : (X ^ 2 * (4)) * (((4) * G + (1) + (1) * T) - ((-1) * W + (-1) * (T * W))) = 0 := by
    linear_combination (-1 - W - T - T * W + 2 * X + 2 * X * W) * hG + (G + T * G - 2 * X * G) * hW + (4 * G + 2 * X + 2 * X * W) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_f
  linear_combination this

lemma e1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 8 * X + 4 * T - 3) (hG : G * (W - 1) = -((2 * T - 2) * X)) : (-7 + 44 * X - 256 * X ^ 3) * derivative ℚ ((4) * G + (1) + (1) * T) = (-64 * X + 256 * X ^ 2) * W + (-14 - 16 * X + 256 * X ^ 2) * (T * W) := by
  have h := mod_d0 W (T * W) ((4) * G + (1) + (1) * T) (-1) (-1) (0) (0) dl5 dl5 (e0 T W G hT hW hG)
  linear_combination (-7 + 44 * X - 256 * X ^ 3) * h + (-1) * hW1 T W G hT hW hG + (-1) * hU1 T W G hT hW hG

lemma e2 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 8 * X + 4 * T - 3) (hG : G * (W - 1) = -((2 * T - 2) * X)) : (-7 + 44 * X - 256 * X ^ 3) * ((44 - 768 * X ^ 2) * derivative ℚ ((4) * G + (1) + (1) * T) + (-7 + 44 * X - 256 * X ^ 3) * derivative ℚ (derivative ℚ ((4) * G + (1) + (1) * T)))
    = (504 - 7264 * X + 22528 * X ^ 2 + 43008 * X ^ 3 - 196608 * X ^ 4) * W + (-140 - 4096 * X + 27904 * X ^ 2 + 12288 * X ^ 3 - 196608 * X ^ 4) * (T * W) := by
  have h := mod_d W (T * W) ((4) * G + (1) + (1) * T) (-7 + 44 * X - 256 * X ^ 3) (44 - 768 * X ^ 2) (4 + 16 * X - 128 * X ^ 2) (-4 + 32 * X) (-4 + 48 * X - 128 * X ^ 2) (18 - 16 * X - 256 * X ^ 2)
    (-64 * X + 256 * X ^ 2) (-14 - 16 * X + 256 * X ^ 2) (-64 + 512 * X) (-16 + 512 * X) dl4 dl6 dl7 (hW1 T W G hT hW hG) (hU1 T W G hT hW hG) (e1 T W G hT hW hG)
  linear_combination h

/-- The second-order equation of H. -/
lemma ode2 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 8 * X + 4 * T - 3) (hG : G * (W - 1) = -((2 * T - 2) * X)) : (49 - 476 * X + 1056 * X ^ 2 + 1792 * X ^ 3 - 6144 * X ^ 4) * derivative ℚ (derivative ℚ ((4) * G + (1) + (1) * T)) + (14 - 528 * X + 2688 * X ^ 2 - 3072 * X ^ 3) * derivative ℚ ((4) * G + (1) + (1) * T)
    + (504 - 2880 * X + 3072 * X ^ 2) * ((4) * G + (1) + (1) * T) = 0 := by
  have hm : (X ^ 0 * (14 - 88 * X + 512 * X ^ 3)) * ((49 - 476 * X + 1056 * X ^ 2 + 1792 * X ^ 3 - 6144 * X ^ 4) * derivative ℚ (derivative ℚ ((4) * G + (1) + (1) * T)) + (14 - 528 * X + 2688 * X ^ 2 - 3072 * X ^ 3) * derivative ℚ ((4) * G + (1) + (1) * T)
      + (504 - 2880 * X + 3072 * X ^ 2) * ((4) * G + (1) + (1) * T)) = 0 := by
    linear_combination (7056 - 84672 * X + 296448 * X ^ 2 - 12288 * X ^ 3 - 1474560 * X ^ 4 + 1572864 * X ^ 5) * e0 T W G hT hW hG + (-644 + 3168 * X + 5376 * X ^ 2 - 30720 * X ^ 3) * e1 T W G hT hW hG + (14 - 48 * X) * e2 T W G hT hW hG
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
lemma hY (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 8 * X + 4 * T - 3) (hG : G * (W - 1) = -((2 * T - 2) * X)) : (49 - 476 * X + 1056 * X ^ 2 + 1792 * X ^ 3 - 6144 * X ^ 4) * derivative ℚ (derivative ℚ G) + (14 - 528 * X + 2688 * X ^ 2 - 3072 * X ^ 3) * derivative ℚ G + (504 - 2880 * X + 3072 * X ^ 2) * G
    = (-126 + 720 * X - 768 * X ^ 2) + (-70 + 400 * X - 768 * X ^ 2) * T := by
  have h := ode2 T W G hT hW hG
  rw [ddH_eq, dH_eq] at h
  have hm : (X ^ 0 * (4 - 32 * X + 64 * X ^ 2)) * ((49 - 476 * X + 1056 * X ^ 2 + 1792 * X ^ 3 - 6144 * X ^ 4) * derivative ℚ (derivative ℚ G) + (14 - 528 * X + 2688 * X ^ 2 - 3072 * X ^ 3) * derivative ℚ G + (504 - 2880 * X + 3072 * X ^ 2) * G
      - ((-126 + 720 * X - 768 * X ^ 2) + (-70 + 400 * X - 768 * X ^ 2) * T)) = 0 := by
    linear_combination (1 - 8 * X + 16 * X ^ 2) * h + (-49 + 672 * X - 2960 * X ^ 2 + 2432 * X ^ 3 + 13312 * X ^ 4 - 24576 * X ^ 5) * hT2 T W G hT hW hG + (-112 + 1536 * X - 6912 * X ^ 2 + 10240 * X ^ 3) * hT1 T W G hT hW hG
  have := (mul_eq_zero.mp hm).resolve_left nz_y
  linear_combination this

/-- The derived differential equation of G. -/
lemma hZ (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 8 * X + 4 * T - 3) (hG : G * (W - 1) = -((2 * T - 2) * X)) : (-70560 + 1150464 * X - 5867520 * X ^ 2 + 10813440 * X ^ 3 - 4718592 * X ^ 4) * G + (-5880 + 149184 * X - 1453056 * X ^ 2 + 6131712 * X ^ 3 - 10518528 * X ^ 4 + 4718592 * X ^ 5) * derivative ℚ G + (5880 + 24864 * X - 1213440 * X ^ 2 + 9093120 * X ^ 3 - 30769152 * X ^ 4 + 52297728 * X ^ 5 - 37748736 * X ^ 6) * derivative ℚ (derivative ℚ G) + (-3430 + 66640 * X - 513632 * X ^ 2 + 1870336 * X ^ 3 - 2314240 * X ^ 4 - 5177344 * X ^ 5 + 20054016 * X ^ 6 - 18874368 * X ^ 7) * derivative ℚ (derivative ℚ (derivative ℚ G)) = 17640 - 287616 * X + 1466880 * X ^ 2 - 2703360 * X ^ 3 + 1179648 * X ^ 4 := by
  have h := hY T W G hT hW hG
  have h' := ord2_d G T (49 - 476 * X + 1056 * X ^ 2 + 1792 * X ^ 3 - 6144 * X ^ 4) (-476 + 2112 * X + 5376 * X ^ 2 - 24576 * X ^ 3) (14 - 528 * X + 2688 * X ^ 2 - 3072 * X ^ 3) (-528 + 5376 * X - 9216 * X ^ 2) (504 - 2880 * X + 3072 * X ^ 2) (-2880 + 6144 * X)
    (-126 + 720 * X - 768 * X ^ 2) (720 - 1536 * X) (-70 + 400 * X - 768 * X ^ 2) (400 - 1536 * X) dl10 dl11 dl12 dl13 dl14 h
  linear_combination (-70 + 680 * X - 2368 * X ^ 2 + 3072 * X ^ 3) * h' + (-540 + 3936 * X - 7680 * X ^ 2) * h + (4900 - 56000 * X + 267520 * X ^ 2 - 614400 * X ^ 3 + 589824 * X ^ 4) * hT1 T W G hT hW hG

/-- The differential equation in the form of the stated recurrence. -/
lemma hT3 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 8 * X + 4 * T - 3) (hG : G * (W - 1) = -((2 * T - 2) * X)) : (5040 * X ^ 3 - 64896 * X ^ 4 + 196608 * X ^ 5 - 98304 * X ^ 6) * G + (420 * X ^ 3 - 9216 * X ^ 4 + 72192 * X ^ 5 - 190464 * X ^ 6 + 98304 * X ^ 7) * derivative ℚ G + (-420 * X ^ 3 - 3216 * X ^ 4 + 75648 * X ^ 5 - 390144 * X ^ 6 + 860160 * X ^ 7 - 786432 * X ^ 8) * derivative ℚ (derivative ℚ G) + (245 * X ^ 3 - 3920 * X ^ 4 + 23248 * X ^ 5 - 53888 * X ^ 6 - 19456 * X ^ 7 + 303104 * X ^ 8 - 393216 * X ^ 9) * derivative ℚ (derivative ℚ (derivative ℚ G)) - (-1260 * X ^ 3 + 16224 * X ^ 4 - 49152 * X ^ 5 + 24576 * X ^ 6) = 0 := by
  have h0 := hZ T W G hT hW hG
  have hm : (X ^ 0 * (-14 + 48 * X)) * ((5040 * X ^ 3 - 64896 * X ^ 4 + 196608 * X ^ 5 - 98304 * X ^ 6) * G + (420 * X ^ 3 - 9216 * X ^ 4 + 72192 * X ^ 5 - 190464 * X ^ 6 + 98304 * X ^ 7) * derivative ℚ G + (-420 * X ^ 3 - 3216 * X ^ 4 + 75648 * X ^ 5 - 390144 * X ^ 6 + 860160 * X ^ 7 - 786432 * X ^ 8) * derivative ℚ (derivative ℚ G) + (245 * X ^ 3 - 3920 * X ^ 4 + 23248 * X ^ 5 - 53888 * X ^ 6 - 19456 * X ^ 7 + 303104 * X ^ 8 - 393216 * X ^ 9) * derivative ℚ (derivative ℚ (derivative ℚ G)) - (-1260 * X ^ 3 + 16224 * X ^ 4 - 49152 * X ^ 5 + 24576 * X ^ 6)) = 0 := by
    linear_combination (X ^ 3) * h0
  exact (mul_eq_zero.mp hm).resolve_left nz_g

lemma hTC (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 8 * X + 4 * T - 3) (hG : G * (W - 1) = -((2 * T - 2) * X)) : C (5040 : ℚ) * (X ^ 3 * (G)) + C (-64896 : ℚ) * (X ^ 4 * (G)) + C (196608 : ℚ) * (X ^ 5 * (G)) + C (-98304 : ℚ) * (X ^ 6 * (G)) + C (490 : ℚ) * (X ^ 0 * (X * derivative ℚ G)) + C (-7420 : ℚ) * (X ^ 1 * (X * derivative ℚ G)) + C (50132 : ℚ) * (X ^ 2 * (X * derivative ℚ G)) + C (-192640 : ℚ) * (X ^ 3 * (X * derivative ℚ G)) + C (423424 : ℚ) * (X ^ 4 * (X * derivative ℚ G)) + C (-444416 : ℚ) * (X ^ 5 * (X * derivative ℚ G)) + C (98304 : ℚ) * (X ^ 6 * (X * derivative ℚ G)) + C (-735 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) + C (11340 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) + C (-72960 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) + C (237312 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ G))) + C (-331776 : ℚ) * (X ^ 4 * (X * derivative ℚ (X * derivative ℚ G))) + C (-49152 : ℚ) * (X ^ 5 * (X * derivative ℚ (X * derivative ℚ G))) + C (393216 : ℚ) * (X ^ 6 * (X * derivative ℚ (X * derivative ℚ G))) + C (245 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (-3920 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (23248 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (-53888 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (-19456 : ℚ) * (X ^ 4 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (303104 : ℚ) * (X ^ 5 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (-393216 : ℚ) * (X ^ 6 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) - (C (-1260 : ℚ) * X ^ 3 + C (16224 : ℚ) * X ^ 4 + C (-49152 : ℚ) * X ^ 5 + C (24576 : ℚ) * X ^ 6) = 0 := by
  have h := hT3 T W G hT hW hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h + (-735 + 11340 * X - 72960 * X ^ 2 + 237312 * X ^ 3 - 331776 * X ^ 4 - 49152 * X ^ 5 + 393216 * X ^ 6) * theta2 G + (245 - 3920 * X + 23248 * X ^ 2 - 53888 * X ^ 3 - 19456 * X ^ 4 + 303104 * X ^ 5 - 393216 * X ^ 6) * theta3 G

lemma hrec (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 8 * X + 4 * T - 3) (hG : G * (W - 1) = -((2 * T - 2) * X)) (N : ℕ) : ((490) * ((N : ℚ) + 7) ^ 1 + (-735) * ((N : ℚ) + 7) ^ 2 + (245) * ((N : ℚ) + 7) ^ 3) * coeff (N + 7) G + ((22680) * ((N : ℚ) + 7) ^ 0 + (-41860) * ((N : ℚ) + 7) ^ 1 + (23100) * ((N : ℚ) + 7) ^ 2 + (-3920) * ((N : ℚ) + 7) ^ 3) * coeff (N + 6) G + ((-578088) * ((N : ℚ) + 7) ^ 0 + (620948) * ((N : ℚ) + 7) ^ 1 + (-212448) * ((N : ℚ) + 7) ^ 2 + (23248) * ((N : ℚ) + 7) ^ 3) * coeff (N + 5) G + ((4173744) * ((N : ℚ) + 7) ^ 0 + (-3071488) * ((N : ℚ) + 7) ^ 1 + (722304) * ((N : ℚ) + 7) ^ 2 + (-53888) * ((N : ℚ) + 7) ^ 3) * coeff (N + 4) G + ((-5821824) * ((N : ℚ) + 7) ^ 0 + (2143744) * ((N : ℚ) + 7) ^ 1 + (-98304) * ((N : ℚ) + 7) ^ 2 + (-19456) * ((N : ℚ) + 7) ^ 3) * coeff (N + 3) G + ((-36698112) * ((N : ℚ) + 7) ^ 0 + (22779904) * ((N : ℚ) + 7) ^ 1 + (-4595712) * ((N : ℚ) + 7) ^ 2 + (303104) * ((N : ℚ) + 7) ^ 3) * coeff (N + 2) G + ((98402304) * ((N : ℚ) + 7) ^ 0 + (-47087616) * ((N : ℚ) + 7) ^ 1 + (7471104) * ((N : ℚ) + 7) ^ 2 + (-393216) * ((N : ℚ) + 7) ^ 3) * coeff (N + 1) G = 0 := by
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

end OMA.P243764

theorem OMA.solution : type_of% @OMA.S_oeis_a243764.main := by
  intro T W G hT _ hW _ hG _ n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 7 := ⟨n - 7, by omega⟩
  have h := OMA.P243764.hrec T W G hT hW hG N
  have t1 : N + 7 - 1 = N + 6 := by omega
  have t2 : N + 7 - 2 = N + 5 := by omega
  have t3 : N + 7 - 3 = N + 4 := by omega
  have t4 : N + 7 - 4 = N + 3 := by omega
  have t5 : N + 7 - 5 = N + 2 := by omega
  have t6 : N + 7 - 6 = N + 1 := by omega
  simp only [t1, t2, t3, t4, t5, t6]
  push_cast
  linear_combination h
