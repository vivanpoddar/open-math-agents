import OMAStatements.S_oeis_a285195
import Mathlib

namespace OMA.P285195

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

lemma dl2 : derivative ℚ (-1 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl3 : derivative ℚ (2 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl4 : derivative ℚ (-3 + 28 * X - 64 * X ^ 2 : PowerSeries ℚ) = 28 - 128 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl5 : derivative ℚ (1 + X : PowerSeries ℚ) = 1 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl6 : derivative ℚ (-1 + 24 * X - 80 * X ^ 2 : PowerSeries ℚ) = 24 - 160 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl7 : derivative ℚ (-8 + 50 * X : PowerSeries ℚ) = 50 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl8 : derivative ℚ (12 * X + 2 * X ^ 2 : PowerSeries ℚ) = 12 + 4 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl9 : derivative ℚ (12 + 4 * X : PowerSeries ℚ) = 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl10 : derivative ℚ (-3 - 3 * X : PowerSeries ℚ) = -3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl11 : derivative ℚ (-3 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl12 : derivative ℚ (-2 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl13 : derivative ℚ (-54 * X + 891 * X ^ 2 - 4878 * X ^ 3 + 9290 * X ^ 4 - 2152 * X ^ 5 - 640 * X ^ 6 : PowerSeries ℚ) = -54 + 1782 * X - 14634 * X ^ 2 + 37160 * X ^ 3 - 10760 * X ^ 4 - 3840 * X ^ 5 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl14 : derivative ℚ (-108 + 1620 * X - 8424 * X ^ 2 + 14560 * X ^ 3 + 2492 * X ^ 4 - 1920 * X ^ 5 : PowerSeries ℚ) = 1620 - 16848 * X + 43680 * X ^ 2 + 9968 * X ^ 3 - 9600 * X ^ 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl15 : derivative ℚ (-162 + 972 * X - 1620 * X ^ 2 + 3156 * X ^ 3 - 600 * X ^ 4 : PowerSeries ℚ) = 972 - 3240 * X + 9468 * X ^ 2 - 2400 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl16 : derivative ℚ (-120 + 750 * X - 960 * X ^ 2 + 60 * X ^ 3 : PowerSeries ℚ) = 750 - 1920 * X + 180 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl17 : derivative ℚ (-42 + 138 * X + 180 * X ^ 2 : PowerSeries ℚ) = 138 + 360 * X := by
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

lemma nz_f : (X ^ 0 * (4) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_fu

lemma nz_wu : (2 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_w : (X ^ 0 * (2) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_wu

lemma nz_cu : (9 - 84 * X + 192 * X ^ 2 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_c : (X ^ 0 * (9 - 84 * X + 192 * X ^ 2) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_cu

lemma nz_gu : (18 - 132 * X + 60 * X ^ 2 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_g : (X ^ 0 * (18 - 132 * X + 60 * X ^ 2) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_gu

lemma nz_yu : (2 - 16 * X + 32 * X ^ 2 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_y : (X ^ 0 * (2 - 16 * X + 32 * X ^ 2) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_yu

/-- D1 T' = tau T. -/
lemma hT1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 2 * T - 1) (hG : X * (3 - W) * G = 1 - T) : (1 - 4 * X) * derivative ℚ T = (-2) * T := by
  have hT' : T * T = 1 - 4 * X := by linear_combination hT
  have h := dT_rel T (1 - 4 * X) (-4) dl0 hT'
  have h2 : 2 * ((1 - 4 * X) * derivative ℚ T - (-2) * T) = 0 := by
    linear_combination T * h - 2 * derivative ℚ T * hT
  have := half _ h2
  linear_combination this

lemma hT2 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 2 * T - 1) (hG : X * (3 - W) * G = 1 - T) : (1 - 4 * X) * derivative ℚ (derivative ℚ T)
    = (0) * T + (2) * derivative ℚ T := by
  have h := congrArg (derivative ℚ) (hT1 T W G hT hW hG)
  rw [Derivation.leibniz, Derivation.leibniz, dl0, dl12] at h
  simp only [smul_eq_mul] at h
  linear_combination h

/-- The derivative of W in the module spanned by W and T W. -/
lemma hW1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 2 * T - 1) (hG : X * (3 - W) * G = 1 - T) : (-3 + 28 * X - 64 * X ^ 2) * derivative ℚ W = (4 - 16 * X) * W + (2) * (T * W) := by
  have hW' : (1) * (W * W) = (-1) + (2) * T := by linear_combination hW
  have h := dW_rel (1) (0) W (-1) (0) (2) (0) T dl1 dl2 dl3 hW'
  have h1 := hT1 T W G hT hW hG
  have hm : (X ^ 0 * (2)) * ((-3 + 28 * X - 64 * X ^ 2) * derivative ℚ W - ((4 - 16 * X) * W + (2) * (T * W))) = 0 := by
    linear_combination (8 * derivative ℚ W + 8 * W - 32 * X * derivative ℚ W) * hT + (-2 * W - 4 * T * W) * h1 + (-W - 2 * T * W + 4 * X * W + 8 * X * T * W) * h + (2 * derivative ℚ W + 4 * T * derivative ℚ W - 8 * X * derivative ℚ W - 16 * X * T * derivative ℚ W) * hW
  have := (mul_eq_zero.mp hm).resolve_left nz_w
  linear_combination this

lemma hU1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 2 * T - 1) (hG : X * (3 - W) * G = 1 - T) : (-3 + 28 * X - 64 * X ^ 2) * derivative ℚ (T * W) = (2 - 8 * X) * W + (10 - 48 * X) * (T * W) := by
  have e : derivative ℚ (T * W) = T * derivative ℚ W + W * derivative ℚ T := by
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
  rw [e]
  linear_combination T * hW1 T W G hT hW hG + (-3 + 16 * X) * W * hT1 T W G hT hW hG + (2) * W * hT

/-- The generating function in the module spanned by 1, T, W and T W. -/
lemma e0 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 2 * T - 1) (hG : X * (3 - W) * G = 1 - T) : ((12 * X + 2 * X ^ 2) * G + (-3 - 3 * X) + (3) * T) = (1 + X) * W + (-1) * (T * W) := by
  have hm : (X ^ 0 * (4)) * (((12 * X + 2 * X ^ 2) * G + (-3 - 3 * X) + (3) * T) - ((1 + X) * W + (-1) * (T * W))) = 0 := by
    linear_combination (15 + 5 * W + 3 * T + T * W) * hG + (5 * X * G + X * T * G) * hW + (-3 - W + 2 * X * G) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_f
  linear_combination this

lemma e1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 2 * T - 1) (hG : X * (3 - W) * G = 1 - T) : (-3 + 28 * X - 64 * X ^ 2) * derivative ℚ ((12 * X + 2 * X ^ 2) * G + (-3 - 3 * X) + (3) * T) = (-1 + 24 * X - 80 * X ^ 2) * W + (-8 + 50 * X) * (T * W) := by
  have h := mod_d0 W (T * W) ((12 * X + 2 * X ^ 2) * G + (-3 - 3 * X) + (3) * T) (1 + X) (-1) (1) (0) dl5 dl2 (e0 T W G hT hW hG)
  linear_combination (-3 + 28 * X - 64 * X ^ 2) * h + (1 + X) * hW1 T W G hT hW hG + (-1) * hU1 T W G hT hW hG

lemma e2 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 2 * T - 1) (hG : X * (3 - W) * G = 1 - T) : (-3 + 28 * X - 64 * X ^ 2) * ((28 - 128 * X) * derivative ℚ ((12 * X + 2 * X ^ 2) * G + (-3 - 3 * X) + (3) * T) + (-3 + 28 * X - 64 * X ^ 2) * derivative ℚ (derivative ℚ ((12 * X + 2 * X ^ 2) * G + (-3 - 3 * X) + (3) * T)))
    = (-92 + 1428 * X - 7120 * X ^ 2 + 11520 * X ^ 3) * W + (-232 + 2332 * X - 5760 * X ^ 2) * (T * W) := by
  have h := mod_d W (T * W) ((12 * X + 2 * X ^ 2) * G + (-3 - 3 * X) + (3) * T) (-3 + 28 * X - 64 * X ^ 2) (28 - 128 * X) (4 - 16 * X) (2) (2 - 8 * X) (10 - 48 * X)
    (-1 + 24 * X - 80 * X ^ 2) (-8 + 50 * X) (24 - 160 * X) (50) dl4 dl6 dl7 (hW1 T W G hT hW hG) (hU1 T W G hT hW hG) (e1 T W G hT hW hG)
  linear_combination h

/-- The second-order equation of H. -/
lemma ode2 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 2 * T - 1) (hG : X * (3 - W) * G = 1 - T) : (-9 + 150 * X - 838 * X ^ 2 + 1688 * X ^ 3 - 640 * X ^ 4) * derivative ℚ (derivative ℚ ((12 * X + 2 * X ^ 2) * G + (-3 - 3 * X) + (3) * T)) + (-24 + 176 * X - 420 * X ^ 2 + 640 * X ^ 3) * derivative ℚ ((12 * X + 2 * X ^ 2) * G + (-3 - 3 * X) + (3) * T)
    + (-56 + 380 * X - 600 * X ^ 2) * ((12 * X + 2 * X ^ 2) * G + (-3 - 3 * X) + (3) * T) = 0 := by
  have hm : (X ^ 0 * (9 - 84 * X + 192 * X ^ 2)) * ((-9 + 150 * X - 838 * X ^ 2 + 1688 * X ^ 3 - 640 * X ^ 4) * derivative ℚ (derivative ℚ ((12 * X + 2 * X ^ 2) * G + (-3 - 3 * X) + (3) * T)) + (-24 + 176 * X - 420 * X ^ 2 + 640 * X ^ 3) * derivative ℚ ((12 * X + 2 * X ^ 2) * G + (-3 - 3 * X) + (3) * T)
      + (-56 + 380 * X - 600 * X ^ 2) * ((12 * X + 2 * X ^ 2) * G + (-3 - 3 * X) + (3) * T)) = 0 := by
    linear_combination (-504 + 8124 * X - 48072 * X ^ 2 + 123360 * X ^ 3 - 115200 * X ^ 4) * e0 T W G hT hW hG + (324 - 3528 * X + 10548 * X ^ 2 - 5760 * X ^ 3) * e1 T W G hT hW hG + (-9 + 66 * X - 30 * X ^ 2) * e2 T W G hT hW hG
  exact (mul_eq_zero.mp hm).resolve_left nz_c

lemma dH_eq (T G : PowerSeries ℚ) : derivative ℚ ((12 * X + 2 * X ^ 2) * G + (-3 - 3 * X) + (3) * T)
    = (12 + 4 * X) * G + (12 * X + 2 * X ^ 2) * derivative ℚ G + (-3) + (3) * derivative ℚ T := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma ddH_eq (T G : PowerSeries ℚ) : derivative ℚ (derivative ℚ ((12 * X + 2 * X ^ 2) * G + (-3 - 3 * X) + (3) * T))
    = (4) * G + (24 + 8 * X) * derivative ℚ G + (12 * X + 2 * X ^ 2) * derivative ℚ (derivative ℚ G)
      + (0) + (3) * derivative ℚ (derivative ℚ T) := by
  rw [dH_eq]
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

/-- Second-order equation for G with the generator T on the right. -/
lemma hY (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 2 * T - 1) (hG : X * (3 - W) * G = 1 - T) : (-54 * X + 891 * X ^ 2 - 4878 * X ^ 3 + 9290 * X ^ 4 - 2152 * X ^ 5 - 640 * X ^ 6) * derivative ℚ (derivative ℚ G) + (-108 + 1620 * X - 8424 * X ^ 2 + 14560 * X ^ 3 + 2492 * X ^ 4 - 1920 * X ^ 5) * derivative ℚ G + (-162 + 972 * X - 1620 * X ^ 2 + 3156 * X ^ 3 - 600 * X ^ 4) * G
    = (-120 + 750 * X - 960 * X ^ 2 + 60 * X ^ 3) + (-42 + 138 * X + 180 * X ^ 2) * T := by
  have h := ode2 T W G hT hW hG
  rw [ddH_eq, dH_eq] at h
  have hm : (X ^ 0 * (2 - 16 * X + 32 * X ^ 2)) * ((-54 * X + 891 * X ^ 2 - 4878 * X ^ 3 + 9290 * X ^ 4 - 2152 * X ^ 5 - 640 * X ^ 6) * derivative ℚ (derivative ℚ G) + (-108 + 1620 * X - 8424 * X ^ 2 + 14560 * X ^ 3 + 2492 * X ^ 4 - 1920 * X ^ 5) * derivative ℚ G + (-162 + 972 * X - 1620 * X ^ 2 + 3156 * X ^ 3 - 600 * X ^ 4) * G
      - ((-120 + 750 * X - 960 * X ^ 2 + 60 * X ^ 3) + (-42 + 138 * X + 180 * X ^ 2) * T)) = 0 := by
    linear_combination (1 - 8 * X + 16 * X ^ 2) * h + (27 - 558 * X + 4314 * X ^ 2 - 15120 * X ^ 3 + 22176 * X ^ 4 - 7680 * X ^ 5) * hT2 T W G hT hW hG + (126 - 1716 * X + 8400 * X ^ 2 - 17088 * X ^ 3 + 11520 * X ^ 4) * hT1 T W G hT hW hG
  have := (mul_eq_zero.mp hm).resolve_left nz_y
  linear_combination this

/-- The derived differential equation of G. -/
lemma hZ (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 2 * T - 1) (hG : X * (3 - W) * G = 1 - T) : (-4860 + 141912 * X - 1227744 * X ^ 2 + 3794256 * X ^ 3 - 3229488 * X ^ 4 - 524160 * X ^ 5 + 648000 * X ^ 6) * G + (-37260 + 702756 * X - 4733064 * X ^ 2 + 12916512 * X ^ 3 - 8673600 * X ^ 4 - 10486032 * X ^ 5 - 2067840 * X ^ 6 + 3888000 * X ^ 7) * derivative ℚ G + (6804 - 180468 * X + 1846638 * X ^ 2 - 8974188 * X ^ 3 + 19560228 * X ^ 4 - 8881104 * X ^ 5 - 20068320 * X ^ 6 + 3922560 * X ^ 7 + 2995200 * X ^ 8) * derivative ℚ (derivative ℚ G) + (2268 * X - 53946 * X ^ 2 + 497610 * X ^ 3 - 2175420 * X ^ 4 + 4106220 * X ^ 5 - 575352 * X ^ 6 - 6084096 * X ^ 7 + 1787520 * X ^ 8 + 460800 * X ^ 9) * derivative ℚ (derivative ℚ (derivative ℚ G)) = -4860 + 87480 * X - 525960 * X ^ 2 + 1116720 * X ^ 3 - 384480 * X ^ 4 - 21600 * X ^ 5 := by
  have h := hY T W G hT hW hG
  have h' := ord2_d G T (-54 * X + 891 * X ^ 2 - 4878 * X ^ 3 + 9290 * X ^ 4 - 2152 * X ^ 5 - 640 * X ^ 6) (-54 + 1782 * X - 14634 * X ^ 2 + 37160 * X ^ 3 - 10760 * X ^ 4 - 3840 * X ^ 5) (-108 + 1620 * X - 8424 * X ^ 2 + 14560 * X ^ 3 + 2492 * X ^ 4 - 1920 * X ^ 5) (1620 - 16848 * X + 43680 * X ^ 2 + 9968 * X ^ 3 - 9600 * X ^ 4) (-162 + 972 * X - 1620 * X ^ 2 + 3156 * X ^ 3 - 600 * X ^ 4) (972 - 3240 * X + 9468 * X ^ 2 - 2400 * X ^ 3)
    (-120 + 750 * X - 960 * X ^ 2 + 60 * X ^ 3) (750 - 1920 * X + 180 * X ^ 2) (-42 + 138 * X + 180 * X ^ 2) (138 + 360 * X) dl13 dl14 dl15 dl16 dl17 h
  linear_combination (-42 + 306 * X - 372 * X ^ 2 - 720 * X ^ 3) * h' + (-222 + 468 * X + 1800 * X ^ 2) * h + (1764 - 11592 * X + 3924 * X ^ 2 + 49680 * X ^ 3 + 32400 * X ^ 4) * hT1 T W G hT hW hG

/-- The differential equation in the form of the stated recurrence. -/
lemma hT3 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 2 * T - 1) (hG : X * (3 - W) * G = 1 - T) : (-270 * X ^ 2 + 5904 * X ^ 3 - 24012 * X ^ 4 + 15024 * X ^ 5 + 10800 * X ^ 6) * G + (-2070 * X ^ 2 + 23862 * X ^ 3 - 81060 * X ^ 4 + 43604 * X ^ 5 + 108096 * X ^ 6 + 64800 * X ^ 7) * derivative ℚ G + (378 * X ^ 2 - 7254 * X ^ 3 + 48135 * X ^ 4 - 121396 * X ^ 5 + 35992 * X ^ 6 + 175200 * X ^ 7 + 49920 * X ^ 8) * derivative ℚ (derivative ℚ G) + (126 * X ^ 3 - 2073 * X ^ 4 + 12023 * X ^ 5 - 25778 * X ^ 6 - 992 * X ^ 7 + 46688 * X ^ 8 + 7680 * X ^ 9) * derivative ℚ (derivative ℚ (derivative ℚ G)) - (-270 * X ^ 2 + 2880 * X ^ 3 - 7200 * X ^ 4 - 360 * X ^ 5) = 0 := by
  have h0 := hZ T W G hT hW hG
  have hm : (X ^ 0 * (18 - 132 * X + 60 * X ^ 2)) * ((-270 * X ^ 2 + 5904 * X ^ 3 - 24012 * X ^ 4 + 15024 * X ^ 5 + 10800 * X ^ 6) * G + (-2070 * X ^ 2 + 23862 * X ^ 3 - 81060 * X ^ 4 + 43604 * X ^ 5 + 108096 * X ^ 6 + 64800 * X ^ 7) * derivative ℚ G + (378 * X ^ 2 - 7254 * X ^ 3 + 48135 * X ^ 4 - 121396 * X ^ 5 + 35992 * X ^ 6 + 175200 * X ^ 7 + 49920 * X ^ 8) * derivative ℚ (derivative ℚ G) + (126 * X ^ 3 - 2073 * X ^ 4 + 12023 * X ^ 5 - 25778 * X ^ 6 - 992 * X ^ 7 + 46688 * X ^ 8 + 7680 * X ^ 9) * derivative ℚ (derivative ℚ (derivative ℚ G)) - (-270 * X ^ 2 + 2880 * X ^ 3 - 7200 * X ^ 4 - 360 * X ^ 5)) = 0 := by
    linear_combination (X ^ 2) * h0
  exact (mul_eq_zero.mp hm).resolve_left nz_g

lemma hTC (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 2 * T - 1) (hG : X * (3 - W) * G = 1 - T) : C (-270 : ℚ) * (X ^ 2 * (G)) + C (5904 : ℚ) * (X ^ 3 * (G)) + C (-24012 : ℚ) * (X ^ 4 * (G)) + C (15024 : ℚ) * (X ^ 5 * (G)) + C (10800 : ℚ) * (X ^ 6 * (G)) + C (-126 : ℚ) * (X ^ 0 * (X * derivative ℚ G)) + C (1038 : ℚ) * (X ^ 1 * (X * derivative ℚ G)) + C (-227 : ℚ) * (X ^ 2 * (X * derivative ℚ G)) + C (-11220 : ℚ) * (X ^ 3 * (X * derivative ℚ G)) + C (5628 : ℚ) * (X ^ 4 * (X * derivative ℚ G)) + C (26272 : ℚ) * (X ^ 5 * (X * derivative ℚ G)) + C (30240 : ℚ) * (X ^ 6 * (X * derivative ℚ G)) + C (-1035 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) + C (12066 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) + C (-44062 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ G))) + C (38968 : ℚ) * (X ^ 4 * (X * derivative ℚ (X * derivative ℚ G))) + C (35136 : ℚ) * (X ^ 5 * (X * derivative ℚ (X * derivative ℚ G))) + C (26880 : ℚ) * (X ^ 6 * (X * derivative ℚ (X * derivative ℚ G))) + C (126 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (-2073 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (12023 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (-25778 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (-992 : ℚ) * (X ^ 4 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (46688 : ℚ) * (X ^ 5 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (7680 : ℚ) * (X ^ 6 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) - (C (-270 : ℚ) * X ^ 2 + C (2880 : ℚ) * X ^ 3 + C (-7200 : ℚ) * X ^ 4 + C (-360 : ℚ) * X ^ 5) = 0 := by
  have h := hT3 T W G hT hW hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h + (-1035 * X + 12066 * X ^ 2 - 44062 * X ^ 3 + 38968 * X ^ 4 + 35136 * X ^ 5 + 26880 * X ^ 6) * theta2 G + (126 - 2073 * X + 12023 * X ^ 2 - 25778 * X ^ 3 - 992 * X ^ 4 + 46688 * X ^ 5 + 7680 * X ^ 6) * theta3 G

lemma hrec (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 2 * T - 1) (hG : X * (3 - W) * G = 1 - T) (N : ℕ) : ((-126) * ((N : ℚ) + 6) ^ 1 + (126) * ((N : ℚ) + 6) ^ 3) * coeff (N + 6) G + ((-3111) * ((N : ℚ) + 6) ^ 1 + (5184) * ((N : ℚ) + 6) ^ 2 + (-2073) * ((N : ℚ) + 6) ^ 3) * coeff (N + 5) G + ((-47736) * ((N : ℚ) + 6) ^ 0 + (95785) * ((N : ℚ) + 6) ^ 1 + (-60072) * ((N : ℚ) + 6) ^ 2 + (12023) * ((N : ℚ) + 6) ^ 3) * coeff (N + 4) G + ((339012) * ((N : ℚ) + 6) ^ 0 + (-442854) * ((N : ℚ) + 6) ^ 1 + (187940) * ((N : ℚ) + 6) ^ 2 + (-25778) * ((N : ℚ) + 6) ^ 3) * coeff (N + 3) G + ((640452) * ((N : ℚ) + 6) ^ 0 + (-353732) * ((N : ℚ) + 6) ^ 1 + (50872) * ((N : ℚ) + 6) ^ 2 + (-992) * ((N : ℚ) + 6) ^ 3) * coeff (N + 2) G + ((-5073936) * ((N : ℚ) + 6) ^ 0 + (3176512) * ((N : ℚ) + 6) ^ 1 + (-665184) * ((N : ℚ) + 6) ^ 2 + (46688) * ((N : ℚ) + 6) ^ 3) * coeff (N + 1) G + ((-861840) * ((N : ℚ) + 6) ^ 0 + (537120) * ((N : ℚ) + 6) ^ 1 + (-111360) * ((N : ℚ) + 6) ^ 2 + (7680) * ((N : ℚ) + 6) ^ 3) * coeff (N + 0) G = 0 := by
  have h := congrArg (coeff (N + 6)) (hTC T W G hT hW hG)
  have e2_0 : coeff (N + 6) (X ^ 2 * (G)) = ((N : ℚ) + 4) ^ 0 * coeff (N + 4) G := by
    rw [show N + 6 = N + 4 + 2 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e3_0 : coeff (N + 6) (X ^ 3 * (G)) = ((N : ℚ) + 3) ^ 0 * coeff (N + 3) G := by
    rw [show N + 6 = N + 3 + 3 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e4_0 : coeff (N + 6) (X ^ 4 * (G)) = ((N : ℚ) + 2) ^ 0 * coeff (N + 2) G := by
    rw [show N + 6 = N + 2 + 4 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e5_0 : coeff (N + 6) (X ^ 5 * (G)) = ((N : ℚ) + 1) ^ 0 * coeff (N + 1) G := by
    rw [show N + 6 = N + 1 + 5 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e6_0 : coeff (N + 6) (X ^ 6 * (G)) = ((N : ℚ) + 0) ^ 0 * coeff (N + 0) G := by
    rw [show N + 6 = N + 0 + 6 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e0_1 : coeff (N + 6) (X ^ 0 * (X * derivative ℚ G)) = ((N : ℚ) + 6) ^ 1 * coeff (N + 6) G := by
    rw [show N + 6 = N + 6 + 0 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e1_1 : coeff (N + 6) (X ^ 1 * (X * derivative ℚ G)) = ((N : ℚ) + 5) ^ 1 * coeff (N + 5) G := by
    rw [show N + 6 = N + 5 + 1 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e2_1 : coeff (N + 6) (X ^ 2 * (X * derivative ℚ G)) = ((N : ℚ) + 4) ^ 1 * coeff (N + 4) G := by
    rw [show N + 6 = N + 4 + 2 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e3_1 : coeff (N + 6) (X ^ 3 * (X * derivative ℚ G)) = ((N : ℚ) + 3) ^ 1 * coeff (N + 3) G := by
    rw [show N + 6 = N + 3 + 3 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e4_1 : coeff (N + 6) (X ^ 4 * (X * derivative ℚ G)) = ((N : ℚ) + 2) ^ 1 * coeff (N + 2) G := by
    rw [show N + 6 = N + 2 + 4 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e5_1 : coeff (N + 6) (X ^ 5 * (X * derivative ℚ G)) = ((N : ℚ) + 1) ^ 1 * coeff (N + 1) G := by
    rw [show N + 6 = N + 1 + 5 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e6_1 : coeff (N + 6) (X ^ 6 * (X * derivative ℚ G)) = ((N : ℚ) + 0) ^ 1 * coeff (N + 0) G := by
    rw [show N + 6 = N + 0 + 6 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e1_2 : coeff (N + 6) (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 5) ^ 2 * coeff (N + 5) G := by
    rw [show N + 6 = N + 5 + 1 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e2_2 : coeff (N + 6) (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 4) ^ 2 * coeff (N + 4) G := by
    rw [show N + 6 = N + 4 + 2 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e3_2 : coeff (N + 6) (X ^ 3 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 3) ^ 2 * coeff (N + 3) G := by
    rw [show N + 6 = N + 3 + 3 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e4_2 : coeff (N + 6) (X ^ 4 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 2) ^ 2 * coeff (N + 2) G := by
    rw [show N + 6 = N + 2 + 4 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e5_2 : coeff (N + 6) (X ^ 5 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 1) ^ 2 * coeff (N + 1) G := by
    rw [show N + 6 = N + 1 + 5 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e6_2 : coeff (N + 6) (X ^ 6 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 0) ^ 2 * coeff (N + 0) G := by
    rw [show N + 6 = N + 0 + 6 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e0_3 : coeff (N + 6) (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 6) ^ 3 * coeff (N + 6) G := by
    rw [show N + 6 = N + 6 + 0 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e1_3 : coeff (N + 6) (X ^ 1 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 5) ^ 3 * coeff (N + 5) G := by
    rw [show N + 6 = N + 5 + 1 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e2_3 : coeff (N + 6) (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 4) ^ 3 * coeff (N + 4) G := by
    rw [show N + 6 = N + 4 + 2 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e3_3 : coeff (N + 6) (X ^ 3 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 3) ^ 3 * coeff (N + 3) G := by
    rw [show N + 6 = N + 3 + 3 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e4_3 : coeff (N + 6) (X ^ 4 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 2) ^ 3 * coeff (N + 2) G := by
    rw [show N + 6 = N + 2 + 4 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e5_3 : coeff (N + 6) (X ^ 5 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 1) ^ 3 * coeff (N + 1) G := by
    rw [show N + 6 = N + 1 + 5 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e6_3 : coeff (N + 6) (X ^ 6 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 0) ^ 3 * coeff (N + 0) G := by
    rw [show N + 6 = N + 0 + 6 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have s2 : coeff (N + 6) (X ^ 2 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s3 : coeff (N + 6) (X ^ 3 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s4 : coeff (N + 6) (X ^ 4 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s5 : coeff (N + 6) (X ^ 5 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [map_add, map_sub, coeff_C_mul, e2_0, e3_0, e4_0, e5_0, e6_0, e0_1, e1_1, e2_1, e3_1, e4_1, e5_1, e6_1, e1_2, e2_2, e3_2, e4_2, e5_2, e6_2, e0_3, e1_3, e2_3, e3_3, e4_3, e5_3, e6_3, s2, s3, s4, s5, map_zero, mul_zero, sub_zero, add_zero] at h
  linear_combination h

end OMA.P285195

theorem OMA.solution : type_of% @OMA.S_oeis_a285195.main := by
  intro T W G hT _ hW _ hG n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 6 := ⟨n - 6, by omega⟩
  have h := OMA.P285195.hrec T W G hT hW hG N
  have t1 : N + 6 - 1 = N + 5 := by omega
  have t2 : N + 6 - 2 = N + 4 := by omega
  have t3 : N + 6 - 3 = N + 3 := by omega
  have t4 : N + 6 - 4 = N + 2 := by omega
  have t5 : N + 6 - 5 = N + 1 := by omega
  have t6 : N + 6 - 6 = N + 0 := by omega
  simp only [t1, t2, t3, t4, t5, t6]
  push_cast
  linear_combination h
