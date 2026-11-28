import OMAStatements.S_oeis_a243255
import Mathlib

namespace OMA.P243255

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

lemma dl0 : derivative ℚ (1 - 2 * X - 3 * X ^ 2 : PowerSeries ℚ) = -2 - 6 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl1 : derivative ℚ (X : PowerSeries ℚ) = 1 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl2 : derivative ℚ (-2 + 3 * X : PowerSeries ℚ) = 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl3 : derivative ℚ (2 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl4 : derivative ℚ (-4 * X + 29 * X ^ 2 - 30 * X ^ 3 - 63 * X ^ 4 : PowerSeries ℚ) = -4 + 58 * X - 90 * X ^ 2 - 252 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl5 : derivative ℚ (-1 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl6 : derivative ℚ (0 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl7 : derivative ℚ (-1 + 2 * X + 3 * X ^ 2 : PowerSeries ℚ) = 2 + 6 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl8 : derivative ℚ (1 - 9 * X : PowerSeries ℚ) = -9 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl9 : derivative ℚ (-1 - 3 * X : PowerSeries ℚ) = -3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma nz_fu : (1 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_f : (X ^ 0 * (1) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_fu

lemma nz_wu : (2 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_w : (X ^ 1 * (2) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_wu

lemma nz_cu : (4 - 29 * X + 30 * X ^ 2 + 63 * X ^ 3 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_c : (X ^ 1 * (4 - 29 * X + 30 * X ^ 2 + 63 * X ^ 3) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_cu

lemma nz_gu : (2 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_g : (X ^ 0 * (2) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_gu

/-- D1 T' = tau T. -/
lemma hT1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hW : X * W ^ 2 = 2 * T + 3 * X - 2) (hG : 2 * G = 1 - W) : (1 - 2 * X - 3 * X ^ 2) * derivative ℚ T = (-1 - 3 * X) * T := by
  have hT' : T * T = 1 - 2 * X - 3 * X ^ 2 := by linear_combination hT
  have h := dT_rel T (1 - 2 * X - 3 * X ^ 2) (-2 - 6 * X) dl0 hT'
  have h2 : 2 * ((1 - 2 * X - 3 * X ^ 2) * derivative ℚ T - (-1 - 3 * X) * T) = 0 := by
    linear_combination T * h - 2 * derivative ℚ T * hT
  have := half _ h2
  linear_combination this

lemma hT2 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hW : X * W ^ 2 = 2 * T + 3 * X - 2) (hG : 2 * G = 1 - W) : (1 - 2 * X - 3 * X ^ 2) * derivative ℚ (derivative ℚ T)
    = (-3) * T + (1 + 3 * X) * derivative ℚ T := by
  have h := congrArg (derivative ℚ) (hT1 T W G hT hW hG)
  rw [Derivation.leibniz, Derivation.leibniz, dl0, dl9] at h
  simp only [smul_eq_mul] at h
  linear_combination h

/-- The derivative of W in the module spanned by W and T W. -/
lemma hW1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hW : X * W ^ 2 = 2 * T + 3 * X - 2) (hG : 2 * G = 1 - W) : (-4 * X + 29 * X ^ 2 - 30 * X ^ 3 - 63 * X ^ 4) * derivative ℚ W = (1 - 2 * X - 3 * X ^ 2) * W + (-1 + 9 * X) * (T * W) := by
  have hW' : (X) * (W * W) = (-2 + 3 * X) + (2) * T := by linear_combination hW
  have h := dW_rel (X) (1) W (-2 + 3 * X) (3) (2) (0) T dl1 dl2 dl3 hW'
  have h1 := hT1 T W G hT hW hG
  have hm : (X ^ 1 * (2)) * ((-4 * X + 29 * X ^ 2 - 30 * X ^ 3 - 63 * X ^ 4) * derivative ℚ W - ((1 - 2 * X - 3 * X ^ 2) * W + (-1 + 9 * X) * (T * W))) = 0 := by
    linear_combination (4 * W + 8 * X * derivative ℚ W - 4 * X * W - 16 * X ^ 2 * derivative ℚ W - 24 * X ^ 3 * derivative ℚ W) * hT + (-4 * X * W - 4 * X * T * W + 6 * X ^ 2 * W) * h1 + (-2 * X * W - 2 * X * T * W + 7 * X ^ 2 * W + 4 * X ^ 2 * T * W + 6 * X ^ 3 * T * W - 9 * X ^ 4 * W) * h + (2 * W + 2 * T * W + 4 * X * derivative ℚ W - 7 * X * W + 4 * X * T * derivative ℚ W - 4 * X * T * W - 14 * X ^ 2 * derivative ℚ W - 8 * X ^ 2 * T * derivative ℚ W - 6 * X ^ 2 * T * W + 9 * X ^ 3 * W - 12 * X ^ 3 * T * derivative ℚ W + 18 * X ^ 4 * derivative ℚ W) * hW
  have := (mul_eq_zero.mp hm).resolve_left nz_w
  linear_combination this

lemma hU1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hW : X * W ^ 2 = 2 * T + 3 * X - 2) (hG : 2 * G = 1 - W) : (-4 * X + 29 * X ^ 2 - 30 * X ^ 3 - 63 * X ^ 4) * derivative ℚ (T * W) = (-1 + 11 * X - 15 * X ^ 2 - 27 * X ^ 3) * W + (1 + 2 * X - 12 * X ^ 2 - 63 * X ^ 3) * (T * W) := by
  have e : derivative ℚ (T * W) = T * derivative ℚ W + W * derivative ℚ T := by
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
  rw [e]
  linear_combination T * hW1 T W G hT hW hG + (-4 * X + 21 * X ^ 2) * W * hT1 T W G hT hW hG + (-1 + 9 * X) * W * hT

/-- The generating function in the module spanned by 1, T, W and T W. -/
lemma e0 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hW : X * W ^ 2 = 2 * T + 3 * X - 2) (hG : 2 * G = 1 - W) : ((2) * G + (-1)) = (-1) * W + (0) * (T * W) := by
  have hm : (X ^ 0 * (1)) * (((2) * G + (-1)) - ((-1) * W + (0) * (T * W))) = 0 := by
    linear_combination (1) * hG + (0) * hW + (0) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_f
  linear_combination this

lemma e1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hW : X * W ^ 2 = 2 * T + 3 * X - 2) (hG : 2 * G = 1 - W) : (-4 * X + 29 * X ^ 2 - 30 * X ^ 3 - 63 * X ^ 4) * derivative ℚ ((2) * G + (-1)) = (-1 + 2 * X + 3 * X ^ 2) * W + (1 - 9 * X) * (T * W) := by
  have h := mod_d0 W (T * W) ((2) * G + (-1)) (-1) (0) (0) (0) dl5 dl6 (e0 T W G hT hW hG)
  linear_combination (-4 * X + 29 * X ^ 2 - 30 * X ^ 3 - 63 * X ^ 4) * h + (-1) * hW1 T W G hT hW hG + (0) * hU1 T W G hT hW hG

lemma e2 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hW : X * W ^ 2 = 2 * T + 3 * X - 2) (hG : 2 * G = 1 - W) : (-4 * X + 29 * X ^ 2 - 30 * X ^ 3 - 63 * X ^ 4) * ((-4 + 58 * X - 90 * X ^ 2 - 252 * X ^ 3) * derivative ℚ ((2) * G + (-1)) + (-4 * X + 29 * X ^ 2 - 30 * X ^ 3 - 63 * X ^ 4) * derivative ℚ (derivative ℚ ((2) * G + (-1))))
    = (-2 + 16 * X - 78 * X ^ 2 + 210 * X ^ 3 - 72 * X ^ 4 - 378 * X ^ 5) * W + (2 + 18 * X - 276 * X ^ 2 + 342 * X ^ 3 + 1134 * X ^ 4) * (T * W) := by
  have h := mod_d W (T * W) ((2) * G + (-1)) (-4 * X + 29 * X ^ 2 - 30 * X ^ 3 - 63 * X ^ 4) (-4 + 58 * X - 90 * X ^ 2 - 252 * X ^ 3) (1 - 2 * X - 3 * X ^ 2) (-1 + 9 * X) (-1 + 11 * X - 15 * X ^ 2 - 27 * X ^ 3) (1 + 2 * X - 12 * X ^ 2 - 63 * X ^ 3)
    (-1 + 2 * X + 3 * X ^ 2) (1 - 9 * X) (2 + 6 * X) (-9) dl4 dl7 dl8 (hW1 T W G hT hW hG) (hU1 T W G hT hW hG) (e1 T W G hT hW hG)
  linear_combination h

/-- The second-order equation of H. -/
lemma ode2 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hW : X * W ^ 2 = 2 * T + 3 * X - 2) (hG : 2 * G = 1 - W) : (-4 * X + 65 * X ^ 2 - 291 * X ^ 3 + 207 * X ^ 4 + 567 * X ^ 5) * derivative ℚ (derivative ℚ ((2) * G + (-1))) + (-6 + 76 * X - 336 * X ^ 2 + 216 * X ^ 3 + 1134 * X ^ 4) * derivative ℚ ((2) * G + (-1))
    + (-12 + 48 * X) * ((2) * G + (-1)) = 0 := by
  have hm : (X ^ 1 * (4 - 29 * X + 30 * X ^ 2 + 63 * X ^ 3)) * ((-4 * X + 65 * X ^ 2 - 291 * X ^ 3 + 207 * X ^ 4 + 567 * X ^ 5) * derivative ℚ (derivative ℚ ((2) * G + (-1))) + (-6 + 76 * X - 336 * X ^ 2 + 216 * X ^ 3 + 1134 * X ^ 4) * derivative ℚ ((2) * G + (-1))
      + (-12 + 48 * X) * ((2) * G + (-1))) = 0 := by
    linear_combination (-48 * X + 540 * X ^ 2 - 1752 * X ^ 3 + 684 * X ^ 4 + 3024 * X ^ 5) * e0 T W G hT hW hG + (2 + 18 * X - 276 * X ^ 2 + 342 * X ^ 3 + 1134 * X ^ 4) * e1 T W G hT hW hG + (-1 + 9 * X) * e2 T W G hT hW hG
  exact (mul_eq_zero.mp hm).resolve_left nz_c

lemma dH_eq (G : PowerSeries ℚ) : derivative ℚ ((2) * G + (-1))
    = (0) * G + (2) * derivative ℚ G + (0) := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma ddH_eq (G : PowerSeries ℚ) : derivative ℚ (derivative ℚ ((2) * G + (-1)))
    = (0) * G + (0) * derivative ℚ G + (2) * derivative ℚ (derivative ℚ G)
      + (0) := by
  rw [dH_eq]
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

/-- The derived differential equation of G. -/
lemma hZ (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hW : X * W ^ 2 = 2 * T + 3 * X - 2) (hG : 2 * G = 1 - W) : (-24 + 96 * X) * G + (-12 + 152 * X - 672 * X ^ 2 + 432 * X ^ 3 + 2268 * X ^ 4) * derivative ℚ G + (-8 * X + 130 * X ^ 2 - 582 * X ^ 3 + 414 * X ^ 4 + 1134 * X ^ 5) * derivative ℚ (derivative ℚ G) = -12 + 48 * X := by
  have h := ode2 T W G hT hW hG
  rw [ddH_eq, dH_eq] at h
  linear_combination h

/-- The differential equation in the form of the stated recurrence. -/
lemma hT3 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hW : X * W ^ 2 = 2 * T + 3 * X - 2) (hG : 2 * G = 1 - W) : (12 * X - 48 * X ^ 2) * G + (6 * X - 76 * X ^ 2 + 336 * X ^ 3 - 216 * X ^ 4 - 1134 * X ^ 5) * derivative ℚ G + (4 * X ^ 2 - 65 * X ^ 3 + 291 * X ^ 4 - 207 * X ^ 5 - 567 * X ^ 6) * derivative ℚ (derivative ℚ G) - (6 * X - 24 * X ^ 2) = 0 := by
  have h0 := hZ T W G hT hW hG
  have hm : (X ^ 0 * (2)) * ((12 * X - 48 * X ^ 2) * G + (6 * X - 76 * X ^ 2 + 336 * X ^ 3 - 216 * X ^ 4 - 1134 * X ^ 5) * derivative ℚ G + (4 * X ^ 2 - 65 * X ^ 3 + 291 * X ^ 4 - 207 * X ^ 5 - 567 * X ^ 6) * derivative ℚ (derivative ℚ G) - (6 * X - 24 * X ^ 2)) = 0 := by
    linear_combination (-X) * h0
  exact (mul_eq_zero.mp hm).resolve_left nz_g

lemma hTC (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hW : X * W ^ 2 = 2 * T + 3 * X - 2) (hG : 2 * G = 1 - W) : C (12 : ℚ) * (X ^ 1 * (G)) + C (-48 : ℚ) * (X ^ 2 * (G)) + C (2 : ℚ) * (X ^ 0 * (X * derivative ℚ G)) + C (-11 : ℚ) * (X ^ 1 * (X * derivative ℚ G)) + C (45 : ℚ) * (X ^ 2 * (X * derivative ℚ G)) + C (-9 : ℚ) * (X ^ 3 * (X * derivative ℚ G)) + C (-567 : ℚ) * (X ^ 4 * (X * derivative ℚ G)) + C (4 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) + C (-65 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) + C (291 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) + C (-207 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ G))) + C (-567 : ℚ) * (X ^ 4 * (X * derivative ℚ (X * derivative ℚ G))) - (C (6 : ℚ) * X ^ 1 + C (-24 : ℚ) * X ^ 2) = 0 := by
  have h := hT3 T W G hT hW hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h + (4 - 65 * X + 291 * X ^ 2 - 207 * X ^ 3 - 567 * X ^ 4) * theta2 G

lemma hrec (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hW : X * W ^ 2 = 2 * T + 3 * X - 2) (hG : 2 * G = 1 - W) (N : ℕ) : ((2) * ((N : ℚ) + 4) ^ 1 + (4) * ((N : ℚ) + 4) ^ 2) * coeff (N + 4) G + ((-42) * ((N : ℚ) + 4) ^ 0 + (119) * ((N : ℚ) + 4) ^ 1 + (-65) * ((N : ℚ) + 4) ^ 2) * coeff (N + 3) G + ((1026) * ((N : ℚ) + 4) ^ 0 + (-1119) * ((N : ℚ) + 4) ^ 1 + (291) * ((N : ℚ) + 4) ^ 2) * coeff (N + 2) G + ((-1836) * ((N : ℚ) + 4) ^ 0 + (1233) * ((N : ℚ) + 4) ^ 1 + (-207) * ((N : ℚ) + 4) ^ 2) * coeff (N + 1) G + ((-6804) * ((N : ℚ) + 4) ^ 0 + (3969) * ((N : ℚ) + 4) ^ 1 + (-567) * ((N : ℚ) + 4) ^ 2) * coeff (N + 0) G = 0 := by
  have h := congrArg (coeff (N + 4)) (hTC T W G hT hW hG)
  have e1_0 : coeff (N + 4) (X ^ 1 * (G)) = ((N : ℚ) + 3) ^ 0 * coeff (N + 3) G := by
    rw [show N + 4 = N + 3 + 1 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e2_0 : coeff (N + 4) (X ^ 2 * (G)) = ((N : ℚ) + 2) ^ 0 * coeff (N + 2) G := by
    rw [show N + 4 = N + 2 + 2 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e0_1 : coeff (N + 4) (X ^ 0 * (X * derivative ℚ G)) = ((N : ℚ) + 4) ^ 1 * coeff (N + 4) G := by
    rw [show N + 4 = N + 4 + 0 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e1_1 : coeff (N + 4) (X ^ 1 * (X * derivative ℚ G)) = ((N : ℚ) + 3) ^ 1 * coeff (N + 3) G := by
    rw [show N + 4 = N + 3 + 1 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e2_1 : coeff (N + 4) (X ^ 2 * (X * derivative ℚ G)) = ((N : ℚ) + 2) ^ 1 * coeff (N + 2) G := by
    rw [show N + 4 = N + 2 + 2 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e3_1 : coeff (N + 4) (X ^ 3 * (X * derivative ℚ G)) = ((N : ℚ) + 1) ^ 1 * coeff (N + 1) G := by
    rw [show N + 4 = N + 1 + 3 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e4_1 : coeff (N + 4) (X ^ 4 * (X * derivative ℚ G)) = ((N : ℚ) + 0) ^ 1 * coeff (N + 0) G := by
    rw [show N + 4 = N + 0 + 4 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e0_2 : coeff (N + 4) (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 4) ^ 2 * coeff (N + 4) G := by
    rw [show N + 4 = N + 4 + 0 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e1_2 : coeff (N + 4) (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 3) ^ 2 * coeff (N + 3) G := by
    rw [show N + 4 = N + 3 + 1 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e2_2 : coeff (N + 4) (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 2) ^ 2 * coeff (N + 2) G := by
    rw [show N + 4 = N + 2 + 2 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e3_2 : coeff (N + 4) (X ^ 3 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 1) ^ 2 * coeff (N + 1) G := by
    rw [show N + 4 = N + 1 + 3 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e4_2 : coeff (N + 4) (X ^ 4 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 0) ^ 2 * coeff (N + 0) G := by
    rw [show N + 4 = N + 0 + 4 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have s1 : coeff (N + 4) (X ^ 1 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s2 : coeff (N + 4) (X ^ 2 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [map_add, map_sub, coeff_C_mul, e1_0, e2_0, e0_1, e1_1, e2_1, e3_1, e4_1, e0_2, e1_2, e2_2, e3_2, e4_2, s1, s2, map_zero, mul_zero, sub_zero, add_zero] at h
  linear_combination h

end OMA.P243255

theorem OMA.solution : type_of% @OMA.S_oeis_a243255.main := by
  intro T W G hT _ hW _ hG n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 4 := ⟨n - 4, by omega⟩
  have h := OMA.P243255.hrec T W G hT hW hG N
  have t1 : N + 4 - 1 = N + 3 := by omega
  have t2 : N + 4 - 2 = N + 2 := by omega
  have t3 : N + 4 - 3 = N + 1 := by omega
  have t4 : N + 4 - 4 = N + 0 := by omega
  simp only [t1, t2, t3, t4]
  push_cast
  linear_combination h
