import OMAStatements.S_oeis_a243814
import Mathlib

namespace OMA.P243814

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

lemma dl0 : derivative ℚ (1 + 4 * X ^ 2 : PowerSeries ℚ) = 8 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl1 : derivative ℚ (X : PowerSeries ℚ) = 1 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl2 : derivative ℚ (2 + X : PowerSeries ℚ) = 1 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl3 : derivative ℚ (-2 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl4 : derivative ℚ (4 * X - 15 * X ^ 2 + 16 * X ^ 3 - 60 * X ^ 4 : PowerSeries ℚ) = 4 - 30 * X + 48 * X ^ 2 - 240 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl5 : derivative ℚ (-1 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl6 : derivative ℚ (8 * X + 32 * X ^ 3 : PowerSeries ℚ) = 8 + 96 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl7 : derivative ℚ (8 * X - 12 * X ^ 2 + 60 * X ^ 3 : PowerSeries ℚ) = 8 - 24 * X + 180 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl8 : derivative ℚ (4 * X : PowerSeries ℚ) = 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl9 : derivative ℚ (4 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl10 : derivative ℚ (-1 + 4 * X : PowerSeries ℚ) = 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl11 : derivative ℚ (-12 * X ^ 2 + 73 * X ^ 3 - 153 * X ^ 4 + 292 * X ^ 5 - 420 * X ^ 6 : PowerSeries ℚ) = -24 * X + 219 * X ^ 2 - 612 * X ^ 3 + 1460 * X ^ 4 - 2520 * X ^ 5 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl12 : derivative ℚ (-18 * X + 104 * X ^ 2 - 225 * X ^ 3 + 708 * X ^ 4 - 840 * X ^ 5 : PowerSeries ℚ) = -18 + 208 * X - 675 * X ^ 2 + 2832 * X ^ 3 - 4200 * X ^ 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl13 : derivative ℚ (6 - 30 * X + 9 * X ^ 2 : PowerSeries ℚ) = -30 + 18 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl14 : derivative ℚ (-3 + 12 * X - 40 * X ^ 2 : PowerSeries ℚ) = 12 - 80 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl15 : derivative ℚ (3 - 24 * X : PowerSeries ℚ) = -24 := by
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

lemma nz_f : (X ^ 1 * (1) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_fu

lemma nz_wu : (2 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_w : (X ^ 1 * (2) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_wu

lemma nz_cu : (-16 + 60 * X - 64 * X ^ 2 + 240 * X ^ 3 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_c : (X ^ 3 * (-16 + 60 * X - 64 * X ^ 2 + 240 * X ^ 3) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_cu

lemma nz_gu : (-9 + 21 * X : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_g : (X ^ 0 * (-9 + 21 * X) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_gu

lemma nz_yu : (4 + 32 * X ^ 2 + 64 * X ^ 4 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_y : (X ^ 0 * (4 + 32 * X ^ 2 + 64 * X ^ 4) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_yu

/-- D1 T' = tau T. -/
lemma hT1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 + 4 * X ^ 2) (hW : X * W ^ 2 = 2 * (1 - T) + X) (hG : G * (1 - T) = -(X * (1 - W)) - (1 - T)) : (1 + 4 * X ^ 2) * derivative ℚ T = (4 * X) * T := by
  have hT' : T * T = 1 + 4 * X ^ 2 := by linear_combination hT
  have h := dT_rel T (1 + 4 * X ^ 2) (8 * X) dl0 hT'
  have h2 : 2 * ((1 + 4 * X ^ 2) * derivative ℚ T - (4 * X) * T) = 0 := by
    linear_combination T * h - 2 * derivative ℚ T * hT
  have := half _ h2
  linear_combination this

lemma hT2 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 + 4 * X ^ 2) (hW : X * W ^ 2 = 2 * (1 - T) + X) (hG : G * (1 - T) = -(X * (1 - W)) - (1 - T)) : (1 + 4 * X ^ 2) * derivative ℚ (derivative ℚ T)
    = (4) * T + (-4 * X) * derivative ℚ T := by
  have h := congrArg (derivative ℚ) (hT1 T W G hT hW hG)
  rw [Derivation.leibniz, Derivation.leibniz, dl0, dl8] at h
  simp only [smul_eq_mul] at h
  linear_combination h

/-- The derivative of W in the module spanned by W and T W. -/
lemma hW1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 + 4 * X ^ 2) (hW : X * W ^ 2 = 2 * (1 - T) + X) (hG : G * (1 - T) = -(X * (1 - W)) - (1 - T)) : (4 * X - 15 * X ^ 2 + 16 * X ^ 3 - 60 * X ^ 4) * derivative ℚ W = (-1 - 4 * X ^ 2) * W + (1 - 8 * X) * (T * W) := by
  have hW' : (X) * (W * W) = (2 + X) + (-2) * T := by linear_combination hW
  have h := dW_rel (X) (1) W (2 + X) (1) (-2) (0) T dl1 dl2 dl3 hW'
  have h1 := hT1 T W G hT hW hG
  have hm : (X ^ 1 * (2)) * ((4 * X - 15 * X ^ 2 + 16 * X ^ 3 - 60 * X ^ 4) * derivative ℚ W - ((-1 - 4 * X ^ 2) * W + (1 - 8 * X) * (T * W))) = 0 := by
    linear_combination (4 * W + 8 * X * derivative ℚ W + 32 * X ^ 3 * derivative ℚ W) * hT + (-4 * X * W - 4 * X * T * W - 2 * X ^ 2 * W) * h1 + (2 * X * W + 2 * X * T * W + X ^ 2 * W + 8 * X ^ 3 * W + 8 * X ^ 3 * T * W + 4 * X ^ 4 * W) * h + (-2 * W - 2 * T * W - 4 * X * derivative ℚ W - X * W - 4 * X * T * derivative ℚ W - 2 * X ^ 2 * derivative ℚ W - 8 * X ^ 2 * W - 8 * X ^ 2 * T * W - 16 * X ^ 3 * derivative ℚ W - 4 * X ^ 3 * W - 16 * X ^ 3 * T * derivative ℚ W - 8 * X ^ 4 * derivative ℚ W) * hW
  have := (mul_eq_zero.mp hm).resolve_left nz_w
  linear_combination this

lemma hU1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 + 4 * X ^ 2) (hW : X * W ^ 2 = 2 * (1 - T) + X) (hG : G * (1 - T) = -(X * (1 - W)) - (1 - T)) : (4 * X - 15 * X ^ 2 + 16 * X ^ 3 - 60 * X ^ 4) * derivative ℚ (T * W) = (1 - 8 * X + 4 * X ^ 2 - 32 * X ^ 3) * W + (-1 + 12 * X ^ 2 - 60 * X ^ 3) * (T * W) := by
  have e : derivative ℚ (T * W) = T * derivative ℚ W + W * derivative ℚ T := by
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
  rw [e]
  linear_combination T * hW1 T W G hT hW hG + (4 * X - 15 * X ^ 2) * W * hT1 T W G hT hW hG + (1 - 8 * X) * W * hT

/-- The generating function in the module spanned by 1, T, W and T W. -/
lemma e0 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 + 4 * X ^ 2) (hW : X * W ^ 2 = 2 * (1 - T) + X) (hG : G * (1 - T) = -(X * (1 - W)) - (1 - T)) : ((4 * X) * G + (-1 + 4 * X) + (-1) * T) = (-1) * W + (-1) * (T * W) := by
  have hm : (X ^ 1 * (1)) * (((4 * X) * G + (-1 + 4 * X) + (-1) * T) - ((-1) * W + (-1) * (T * W))) = 0 := by
    linear_combination (-1 - T) * hG + (0) * hW + (-1 - G) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_f
  linear_combination this

lemma e1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 + 4 * X ^ 2) (hW : X * W ^ 2 = 2 * (1 - T) + X) (hG : G * (1 - T) = -(X * (1 - W)) - (1 - T)) : (4 * X - 15 * X ^ 2 + 16 * X ^ 3 - 60 * X ^ 4) * derivative ℚ ((4 * X) * G + (-1 + 4 * X) + (-1) * T) = (8 * X + 32 * X ^ 3) * W + (8 * X - 12 * X ^ 2 + 60 * X ^ 3) * (T * W) := by
  have h := mod_d0 W (T * W) ((4 * X) * G + (-1 + 4 * X) + (-1) * T) (-1) (-1) (0) (0) dl5 dl5 (e0 T W G hT hW hG)
  linear_combination (4 * X - 15 * X ^ 2 + 16 * X ^ 3 - 60 * X ^ 4) * h + (-1) * hW1 T W G hT hW hG + (-1) * hU1 T W G hT hW hG

lemma e2 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 + 4 * X ^ 2) (hW : X * W ^ 2 = 2 * (1 - T) + X) (hG : G * (1 - T) = -(X * (1 - W)) - (1 - T)) : (4 * X - 15 * X ^ 2 + 16 * X ^ 3 - 60 * X ^ 4) * ((4 - 30 * X + 48 * X ^ 2 - 240 * X ^ 3) * derivative ℚ ((4 * X) * G + (-1 + 4 * X) + (-1) * T) + (4 * X - 15 * X ^ 2 + 16 * X ^ 3 - 60 * X ^ 4) * derivative ℚ (derivative ℚ ((4 * X) * G + (-1 + 4 * X) + (-1) * T)))
    = (32 * X - 196 * X ^ 2 + 636 * X ^ 3 - 2704 * X ^ 4 + 2032 * X ^ 5 - 7680 * X ^ 6) * W + (32 * X - 268 * X ^ 2 + 1276 * X ^ 3 - 4444 * X ^ 4 + 5760 * X ^ 5 - 14400 * X ^ 6) * (T * W) := by
  have h := mod_d W (T * W) ((4 * X) * G + (-1 + 4 * X) + (-1) * T) (4 * X - 15 * X ^ 2 + 16 * X ^ 3 - 60 * X ^ 4) (4 - 30 * X + 48 * X ^ 2 - 240 * X ^ 3) (-1 - 4 * X ^ 2) (1 - 8 * X) (1 - 8 * X + 4 * X ^ 2 - 32 * X ^ 3) (-1 + 12 * X ^ 2 - 60 * X ^ 3)
    (8 * X + 32 * X ^ 3) (8 * X - 12 * X ^ 2 + 60 * X ^ 3) (8 + 96 * X ^ 2) (8 - 24 * X + 180 * X ^ 2) dl4 dl6 dl7 (hW1 T W G hT hW hG) (hU1 T W G hT hW hG) (e1 T W G hT hW hG)
  linear_combination h

/-- The second-order equation of H. -/
lemma ode2 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 + 4 * X ^ 2) (hW : X * W ^ 2 = 2 * (1 - T) + X) (hG : G * (1 - T) = -(X * (1 - W)) - (1 - T)) : (-12 * X + 73 * X ^ 2 - 153 * X ^ 3 + 292 * X ^ 4 - 420 * X ^ 5) * derivative ℚ (derivative ℚ ((4 * X) * G + (-1 + 4 * X) + (-1) * T)) + (6 - 42 * X + 81 * X ^ 2 + 124 * X ^ 3) * derivative ℚ ((4 * X) * G + (-1 + 4 * X) + (-1) * T)
    + (12 - 72 * X - 124 * X ^ 2) * ((4 * X) * G + (-1 + 4 * X) + (-1) * T) = 0 := by
  have hm : (X ^ 3 * (-16 + 60 * X - 64 * X ^ 2 + 240 * X ^ 3)) * ((-12 * X + 73 * X ^ 2 - 153 * X ^ 3 + 292 * X ^ 4 - 420 * X ^ 5) * derivative ℚ (derivative ℚ ((4 * X) * G + (-1 + 4 * X) + (-1) * T)) + (6 - 42 * X + 81 * X ^ 2 + 124 * X ^ 3) * derivative ℚ ((4 * X) * G + (-1 + 4 * X) + (-1) * T)
      + (12 - 72 * X - 124 * X ^ 2) * ((4 * X) * G + (-1 + 4 * X) + (-1) * T)) = 0 := by
    linear_combination (-192 * X ^ 3 + 1872 * X ^ 4 - 3104 * X ^ 5 + 48 * X ^ 6 - 9344 * X ^ 7 - 29760 * X ^ 8) * e0 T W G hT hW hG + (-72 * X ^ 2 + 640 * X ^ 3 - 1740 * X ^ 4 + 3728 * X ^ 5 - 6720 * X ^ 6) * e1 T W G hT hW hG + (12 * X ^ 2 - 28 * X ^ 3) * e2 T W G hT hW hG
  exact (mul_eq_zero.mp hm).resolve_left nz_c

lemma dH_eq (T G : PowerSeries ℚ) : derivative ℚ ((4 * X) * G + (-1 + 4 * X) + (-1) * T)
    = (4) * G + (4 * X) * derivative ℚ G + (4) + (-1) * derivative ℚ T := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma ddH_eq (T G : PowerSeries ℚ) : derivative ℚ (derivative ℚ ((4 * X) * G + (-1 + 4 * X) + (-1) * T))
    = (0) * G + (8) * derivative ℚ G + (4 * X) * derivative ℚ (derivative ℚ G)
      + (0) + (-1) * derivative ℚ (derivative ℚ T) := by
  rw [dH_eq]
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

/-- Second-order equation for G with the generator T on the right. -/
lemma hY (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 + 4 * X ^ 2) (hW : X * W ^ 2 = 2 * (1 - T) + X) (hG : G * (1 - T) = -(X * (1 - W)) - (1 - T)) : (-12 * X ^ 2 + 73 * X ^ 3 - 153 * X ^ 4 + 292 * X ^ 5 - 420 * X ^ 6) * derivative ℚ (derivative ℚ G) + (-18 * X + 104 * X ^ 2 - 225 * X ^ 3 + 708 * X ^ 4 - 840 * X ^ 5) * derivative ℚ G + (6 - 30 * X + 9 * X ^ 2) * G
    = (-3 + 12 * X - 40 * X ^ 2) + (3 - 24 * X) * T := by
  have h := ode2 T W G hT hW hG
  rw [ddH_eq, dH_eq] at h
  have hm : (X ^ 0 * (4 + 32 * X ^ 2 + 64 * X ^ 4)) * ((-12 * X ^ 2 + 73 * X ^ 3 - 153 * X ^ 4 + 292 * X ^ 5 - 420 * X ^ 6) * derivative ℚ (derivative ℚ G) + (-18 * X + 104 * X ^ 2 - 225 * X ^ 3 + 708 * X ^ 4 - 840 * X ^ 5) * derivative ℚ G + (6 - 30 * X + 9 * X ^ 2) * G
      - ((-3 + 12 * X - 40 * X ^ 2) + (3 - 24 * X) * T)) = 0 := by
    linear_combination (1 + 8 * X ^ 2 + 16 * X ^ 4) * h + (-12 * X + 73 * X ^ 2 - 201 * X ^ 3 + 584 * X ^ 4 - 1032 * X ^ 5 + 1168 * X ^ 6 - 1680 * X ^ 7) * hT2 T W G hT hW hG + (6 - 42 * X + 153 * X ^ 2 - 336 * X ^ 3 + 936 * X ^ 4 - 672 * X ^ 5 + 1680 * X ^ 6) * hT1 T W G hT hW hG
  have := (mul_eq_zero.mp hm).resolve_left nz_y
  linear_combination this

/-- The derived differential equation of G. -/
lemma hZ (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 + 4 * X ^ 2) (hW : X * W ^ 2 = 2 * (1 - T) + X) (hG : G * (1 - T) = -(X * (1 - W)) - (1 - T)) : (54 - 18 * X + 936 * X ^ 2 - 2772 * X ^ 3) * G + (-36 + 390 * X - 3702 * X ^ 2 + 17664 * X ^ 3 - 65988 * X ^ 4 + 126864 * X ^ 5 - 176256 * X ^ 6 + 241920 * X ^ 7) * derivative ℚ G + (-126 * X + 1689 * X ^ 2 - 8871 * X ^ 3 + 27648 * X ^ 4 - 80304 * X ^ 5 + 144048 * X ^ 6 - 187344 * X ^ 7 + 241920 * X ^ 8) * derivative ℚ (derivative ℚ G) + (-36 * X ^ 2 + 507 * X ^ 3 - 2355 * X ^ 4 + 6576 * X ^ 5 - 17112 * X ^ 6 + 28272 * X ^ 7 - 33072 * X ^ 8 + 40320 * X ^ 9) * derivative ℚ (derivative ℚ (derivative ℚ G)) = -36 - 204 * X + 384 * X ^ 2 + 672 * X ^ 3 := by
  have h := hY T W G hT hW hG
  have h' := ord2_d G T (-12 * X ^ 2 + 73 * X ^ 3 - 153 * X ^ 4 + 292 * X ^ 5 - 420 * X ^ 6) (-24 * X + 219 * X ^ 2 - 612 * X ^ 3 + 1460 * X ^ 4 - 2520 * X ^ 5) (-18 * X + 104 * X ^ 2 - 225 * X ^ 3 + 708 * X ^ 4 - 840 * X ^ 5) (-18 + 208 * X - 675 * X ^ 2 + 2832 * X ^ 3 - 4200 * X ^ 4) (6 - 30 * X + 9 * X ^ 2) (-30 + 18 * X)
    (-3 + 12 * X - 40 * X ^ 2) (12 - 80 * X) (3 - 24 * X) (-24) dl11 dl12 dl13 dl14 dl15 h
  linear_combination (3 - 24 * X + 12 * X ^ 2 - 96 * X ^ 3) * h' + (24 - 12 * X + 192 * X ^ 2) * h + (9 - 144 * X + 576 * X ^ 2) * hT1 T W G hT hW hG

/-- The differential equation in the form of the stated recurrence. -/
lemma hT3 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 + 4 * X ^ 2) (hW : X * W ^ 2 = 2 * (1 - T) + X) (hG : G * (1 - T) = -(X * (1 - W)) - (1 - T)) : (-6 * X - 12 * X ^ 2 - 132 * X ^ 3) * G + (4 * X - 34 * X ^ 2 + 332 * X ^ 3 - 1188 * X ^ 4 + 4560 * X ^ 5 - 3456 * X ^ 6 + 11520 * X ^ 7) * derivative ℚ G + (14 * X ^ 2 - 155 * X ^ 3 + 624 * X ^ 4 - 1616 * X ^ 5 + 5152 * X ^ 6 - 3984 * X ^ 7 + 11520 * X ^ 8) * derivative ℚ (derivative ℚ G) + (4 * X ^ 3 - 47 * X ^ 4 + 152 * X ^ 5 - 376 * X ^ 6 + 1024 * X ^ 7 - 752 * X ^ 8 + 1920 * X ^ 9) * derivative ℚ (derivative ℚ (derivative ℚ G)) - (4 * X + 32 * X ^ 2 + 32 * X ^ 3) = 0 := by
  have h0 := hZ T W G hT hW hG
  have hm : (X ^ 0 * (-9 + 21 * X)) * ((-6 * X - 12 * X ^ 2 - 132 * X ^ 3) * G + (4 * X - 34 * X ^ 2 + 332 * X ^ 3 - 1188 * X ^ 4 + 4560 * X ^ 5 - 3456 * X ^ 6 + 11520 * X ^ 7) * derivative ℚ G + (14 * X ^ 2 - 155 * X ^ 3 + 624 * X ^ 4 - 1616 * X ^ 5 + 5152 * X ^ 6 - 3984 * X ^ 7 + 11520 * X ^ 8) * derivative ℚ (derivative ℚ G) + (4 * X ^ 3 - 47 * X ^ 4 + 152 * X ^ 5 - 376 * X ^ 6 + 1024 * X ^ 7 - 752 * X ^ 8 + 1920 * X ^ 9) * derivative ℚ (derivative ℚ (derivative ℚ G)) - (4 * X + 32 * X ^ 2 + 32 * X ^ 3)) = 0 := by
    linear_combination (X) * h0
  exact (mul_eq_zero.mp hm).resolve_left nz_g

lemma hTC (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 + 4 * X ^ 2) (hW : X * W ^ 2 = 2 * (1 - T) + X) (hG : G * (1 - T) = -(X * (1 - W)) - (1 - T)) : C (-6 : ℚ) * (X ^ 1 * (G)) + C (-12 : ℚ) * (X ^ 2 * (G)) + C (-132 : ℚ) * (X ^ 3 * (G)) + C (-2 : ℚ) * (X ^ 0 * (X * derivative ℚ G)) + C (27 : ℚ) * (X ^ 1 * (X * derivative ℚ G)) + C (12 : ℚ) * (X ^ 2 * (X * derivative ℚ G)) + C (-324 : ℚ) * (X ^ 3 * (X * derivative ℚ G)) + C (1456 : ℚ) * (X ^ 4 * (X * derivative ℚ G)) + C (-976 : ℚ) * (X ^ 5 * (X * derivative ℚ G)) + C (3840 : ℚ) * (X ^ 6 * (X * derivative ℚ G)) + C (2 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) + C (-14 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) + C (168 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) + C (-488 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ G))) + C (2080 : ℚ) * (X ^ 4 * (X * derivative ℚ (X * derivative ℚ G))) + C (-1728 : ℚ) * (X ^ 5 * (X * derivative ℚ (X * derivative ℚ G))) + C (5760 : ℚ) * (X ^ 6 * (X * derivative ℚ (X * derivative ℚ G))) + C (4 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (-47 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (152 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (-376 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (1024 : ℚ) * (X ^ 4 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (-752 : ℚ) * (X ^ 5 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (1920 : ℚ) * (X ^ 6 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) - (C (4 : ℚ) * X ^ 1 + C (32 : ℚ) * X ^ 2 + C (32 : ℚ) * X ^ 3) = 0 := by
  have h := hT3 T W G hT hW hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h + (2 - 14 * X + 168 * X ^ 2 - 488 * X ^ 3 + 2080 * X ^ 4 - 1728 * X ^ 5 + 5760 * X ^ 6) * theta2 G + (4 - 47 * X + 152 * X ^ 2 - 376 * X ^ 3 + 1024 * X ^ 4 - 752 * X ^ 5 + 1920 * X ^ 6) * theta3 G

lemma hrec (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 + 4 * X ^ 2) (hW : X * W ^ 2 = 2 * (1 - T) + X) (hG : G * (1 - T) = -(X * (1 - W)) - (1 - T)) (N : ℕ) : ((-2) * ((N : ℚ) + 6) ^ 1 + (2) * ((N : ℚ) + 6) ^ 2 + (4) * ((N : ℚ) + 6) ^ 3) * coeff (N + 6) G + ((-86) * ((N : ℚ) + 6) ^ 1 + (127) * ((N : ℚ) + 6) ^ 2 + (-47) * ((N : ℚ) + 6) ^ 3) * coeff (N + 5) G + ((-580) * ((N : ℚ) + 6) ^ 0 + (1164) * ((N : ℚ) + 6) ^ 1 + (-744) * ((N : ℚ) + 6) ^ 2 + (152) * ((N : ℚ) + 6) ^ 3) * coeff (N + 4) G + ((6600) * ((N : ℚ) + 6) ^ 0 + (-7548) * ((N : ℚ) + 6) ^ 1 + (2896) * ((N : ℚ) + 6) ^ 2 + (-376) * ((N : ℚ) + 6) ^ 3) * coeff (N + 3) G + ((-38080) * ((N : ℚ) + 6) ^ 0 + (33968) * ((N : ℚ) + 6) ^ 1 + (-10208) * ((N : ℚ) + 6) ^ 2 + (1024) * ((N : ℚ) + 6) ^ 3) * coeff (N + 2) G + ((55680) * ((N : ℚ) + 6) ^ 0 + (-40096) * ((N : ℚ) + 6) ^ 1 + (9552) * ((N : ℚ) + 6) ^ 2 + (-752) * ((N : ℚ) + 6) ^ 3) * coeff (N + 1) G + ((-230400) * ((N : ℚ) + 6) ^ 0 + (142080) * ((N : ℚ) + 6) ^ 1 + (-28800) * ((N : ℚ) + 6) ^ 2 + (1920) * ((N : ℚ) + 6) ^ 3) * coeff (N + 0) G = 0 := by
  have h := congrArg (coeff (N + 6)) (hTC T W G hT hW hG)
  have e1_0 : coeff (N + 6) (X ^ 1 * (G)) = ((N : ℚ) + 5) ^ 0 * coeff (N + 5) G := by
    rw [show N + 6 = N + 5 + 1 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e2_0 : coeff (N + 6) (X ^ 2 * (G)) = ((N : ℚ) + 4) ^ 0 * coeff (N + 4) G := by
    rw [show N + 6 = N + 4 + 2 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e3_0 : coeff (N + 6) (X ^ 3 * (G)) = ((N : ℚ) + 3) ^ 0 * coeff (N + 3) G := by
    rw [show N + 6 = N + 3 + 3 from rfl, coeff_X_pow_mul]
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
  have e0_2 : coeff (N + 6) (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 6) ^ 2 * coeff (N + 6) G := by
    rw [show N + 6 = N + 6 + 0 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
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
  have s1 : coeff (N + 6) (X ^ 1 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s2 : coeff (N + 6) (X ^ 2 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s3 : coeff (N + 6) (X ^ 3 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [map_add, map_sub, coeff_C_mul, e1_0, e2_0, e3_0, e0_1, e1_1, e2_1, e3_1, e4_1, e5_1, e6_1, e0_2, e1_2, e2_2, e3_2, e4_2, e5_2, e6_2, e0_3, e1_3, e2_3, e3_3, e4_3, e5_3, e6_3, s1, s2, s3, map_zero, mul_zero, sub_zero, add_zero] at h
  linear_combination h

end OMA.P243814

theorem OMA.solution : type_of% @OMA.S_oeis_a243814.main := by
  intro T W G hT _ hW _ hG _ n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 6 := ⟨n - 6, by omega⟩
  have h := OMA.P243814.hrec T W G hT hW hG N
  have t1 : N + 6 - 1 = N + 5 := by omega
  have t2 : N + 6 - 2 = N + 4 := by omega
  have t3 : N + 6 - 3 = N + 3 := by omega
  have t4 : N + 6 - 4 = N + 2 := by omega
  have t5 : N + 6 - 5 = N + 1 := by omega
  have t6 : N + 6 - 6 = N + 0 := by omega
  simp only [t1, t2, t3, t4, t5, t6]
  push_cast
  linear_combination h
