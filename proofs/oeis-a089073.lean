import OMAStatements.S_oeis_a089073
import Mathlib

namespace OMA.P089073

open PowerSeries

lemma dOfNat (m : ℕ) [m.AtLeastTwo] : derivative ℚ (ofNat(m) : PowerSeries ℚ) = 0 := by
  rw [← Nat.cast_ofNat (R := PowerSeries ℚ)]
  exact Derivation.map_natCast _ _

/-- Differentiating a relation H = a + b B1 + c B2. -/
lemma mod3_d0 (B1 B2 H a b c a' b' c' : PowerSeries ℚ) (ha : derivative ℚ a = a') (hb : derivative ℚ b = b')
    (hc : derivative ℚ c = c') (e0 : H = a + b * B1 + c * B2) :
    derivative ℚ H = a' + b' * B1 + b * derivative ℚ B1 + c' * B2 + c * derivative ℚ B2 := by
  have h := congrArg (derivative ℚ) e0
  simp only [map_add, Derivation.leibniz, smul_eq_mul] at h
  rw [ha, hb, hc] at h
  linear_combination h

/-- Differentiating a relation in a three-dimensional module closed under the derivative. -/
lemma mod3_d (B1 B2 H K K' m10 m11 m12 m20 m21 m22 a b c a' b' c' : PowerSeries ℚ) (hK : derivative ℚ K = K')
    (ha : derivative ℚ a = a') (hb : derivative ℚ b = b') (hc : derivative ℚ c = c')
    (h1 : K * derivative ℚ B1 = m10 + m11 * B1 + m12 * B2)
    (h2 : K * derivative ℚ B2 = m20 + m21 * B1 + m22 * B2)
    (e1 : K * derivative ℚ H = a + b * B1 + c * B2) :
    K * (K' * derivative ℚ H + K * derivative ℚ (derivative ℚ H))
      = (a' * K + b * m10 + c * m20) + (b' * K + b * m11 + c * m21) * B1
        + (c' * K + b * m12 + c * m22) * B2 := by
  have h := congrArg (derivative ℚ) e1
  simp only [map_add, Derivation.leibniz, smul_eq_mul] at h
  rw [hK, ha, hb, hc] at h
  linear_combination K * h + b * h1 + c * h2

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

lemma dl0 : derivative ℚ (-X + 108 * X ^ 5 : PowerSeries ℚ) = -1 + 540 * X ^ 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl1 : derivative ℚ (-1 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl2 : derivative ℚ (1 + 2 * X : PowerSeries ℚ) = 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl3 : derivative ℚ (0 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl4 : derivative ℚ (-12 * X ^ 2 - 24 * X ^ 3 : PowerSeries ℚ) = -24 * X - 72 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl5 : derivative ℚ (-2 * X - 72 * X ^ 4 + 72 * X ^ 5 : PowerSeries ℚ) = -2 - 288 * X ^ 3 + 360 * X ^ 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl6 : derivative ℚ (8 * X ^ 2 + 16 * X ^ 3 : PowerSeries ℚ) = 16 * X + 48 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl7 : derivative ℚ (2 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl8 : derivative ℚ (12 + 8 * X + 480 * X ^ 3 - 240 * X ^ 4 - 672 * X ^ 5 : PowerSeries ℚ) = 8 + 1440 * X ^ 2 - 960 * X ^ 3 - 3360 * X ^ 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl9 : derivative ℚ (-6 - 16 * X - 8 * X ^ 2 + 1080 * X ^ 4 + 3456 * X ^ 5 + 2592 * X ^ 6 : PowerSeries ℚ) = -16 - 16 * X + 4320 * X ^ 3 + 17280 * X ^ 4 + 15552 * X ^ 5 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl10 : derivative ℚ (-2 * X - 8 * X ^ 2 - 8 * X ^ 3 + 216 * X ^ 5 + 864 * X ^ 6 + 864 * X ^ 7 : PowerSeries ℚ) = -2 - 16 * X - 24 * X ^ 2 + 1080 * X ^ 4 + 5184 * X ^ 5 + 6048 * X ^ 6 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl11 : derivative ℚ (-6 - 20 * X - 96 * X ^ 2 - 432 * X ^ 3 - 8 * X ^ 4 + 336 * X ^ 5 : PowerSeries ℚ) = -20 - 192 * X - 1296 * X ^ 2 - 32 * X ^ 3 + 1680 * X ^ 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl12 : derivative ℚ (8 + 1440 * X ^ 2 - 960 * X ^ 3 - 3360 * X ^ 4 : PowerSeries ℚ) = 2880 * X - 2880 * X ^ 2 - 13440 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl13 : derivative ℚ (-4 - 8 * X + 4800 * X ^ 3 + 17040 * X ^ 4 + 14880 * X ^ 5 : PowerSeries ℚ) = -8 + 14400 * X ^ 2 + 68160 * X ^ 3 + 74400 * X ^ 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl14 : derivative ℚ (-8 - 32 * X - 32 * X ^ 2 + 2160 * X ^ 4 + 8640 * X ^ 5 + 8640 * X ^ 6 : PowerSeries ℚ) = -32 - 64 * X + 8640 * X ^ 3 + 43200 * X ^ 4 + 51840 * X ^ 5 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl15 : derivative ℚ (-20 - 192 * X - 1296 * X ^ 2 - 32 * X ^ 3 + 1680 * X ^ 4 : PowerSeries ℚ) = -192 - 2592 * X - 96 * X ^ 2 + 6720 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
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

lemma nz_w : (X ^ 0 * (2) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_wu

lemma nz_2u : (1 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_2 : (X ^ 0 * (1) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_2u

lemma nz_cu : (-8 + 864 * X ^ 4 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_c : (X ^ 3 * (-8 + 864 * X ^ 4) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_cu

lemma nz_gu : (2 + 12 * X + 24 * X ^ 2 + 16 * X ^ 3 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_g : (X ^ 0 * (2 + 12 * X + 24 * X ^ 2 + 16 * X ^ 3) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_gu

/-- The derivative of T in the module spanned by 1, T, T^2. -/
lemma hB1 (T G : PowerSeries ℚ) (hT : T ^ 2 - 4 * X ^ 2 * T ^ 3 = 1) (hG : 2 * G = (1 + 2 * X) * T - 1) : (-X + 108 * X ^ 5) * derivative ℚ T = (-12 * X ^ 2) + (-72 * X ^ 4) * T + (8 * X ^ 2) * T ^ 2 := by
  have h := congrArg (derivative ℚ) hT
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one] at h
  have hm : (X ^ 0 * (2)) * ((-X + 108 * X ^ 5) * derivative ℚ T - ((-12 * X ^ 2) + (-72 * X ^ 4) * T + (8 * X ^ 2) * T ^ 2)) = 0 := by
    linear_combination (-X * T - 6 * X ^ 3 + 4 * X ^ 3 * T ^ 2 + 72 * X ^ 5 * T) * h + (2 * X * derivative ℚ T - 24 * X ^ 2 - 8 * X ^ 2 * T ^ 2 - 12 * X ^ 3 * T * derivative ℚ T - 144 * X ^ 4 * T - 216 * X ^ 5 * derivative ℚ T) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_w
  linear_combination this

lemma hB2 (T G : PowerSeries ℚ) (hT : T ^ 2 - 4 * X ^ 2 * T ^ 3 = 1) (hG : 2 * G = (1 + 2 * X) * T - 1) : (-X + 108 * X ^ 5) * derivative ℚ (T ^ 2) = (-4) + (-24 * X ^ 2) * T + (4 - 144 * X ^ 4) * T ^ 2 := by
  have hd : derivative ℚ (T ^ 2) = 2 * T * derivative ℚ T := by
    rw [pow_two, Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  rw [hd]
  have hm : (X ^ 0 * (1)) * ((-X + 108 * X ^ 5) * (2 * T * derivative ℚ T) - ((-4) + (-24 * X ^ 2) * T + (4 - 144 * X ^ 4) * T ^ 2)) = 0 := by
    linear_combination (2 * T) * hB1 T G hT hG + (-4) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_2
  linear_combination this

/-- The generating function in the module spanned by 1, T, T^2. -/
lemma e0 (T G : PowerSeries ℚ) (hT : T ^ 2 - 4 * X ^ 2 * T ^ 3 = 1) (hG : 2 * G = (1 + 2 * X) * T - 1) : ((2) * G) = (-1) + (1 + 2 * X) * T + (0) * T ^ 2 := by
  have hm : (X ^ 0 * (1)) * (((2) * G) - ((-1) + (1 + 2 * X) * T + (0) * T ^ 2)) = 0 := by
    linear_combination (1) * hG + (0) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_f
  linear_combination this

lemma e1 (T G : PowerSeries ℚ) (hT : T ^ 2 - 4 * X ^ 2 * T ^ 3 = 1) (hG : 2 * G = (1 + 2 * X) * T - 1) : (-X + 108 * X ^ 5) * derivative ℚ ((2) * G) = (-12 * X ^ 2 - 24 * X ^ 3) + (-2 * X - 72 * X ^ 4 + 72 * X ^ 5) * T + (8 * X ^ 2 + 16 * X ^ 3) * T ^ 2 := by
  have h := mod3_d0 T (T ^ 2) ((2) * G) (-1) (1 + 2 * X) (0) (0) (2) (0)
    dl1 dl2 dl3 (e0 T G hT hG)
  linear_combination (-X + 108 * X ^ 5) * h + (1 + 2 * X) * hB1 T G hT hG + (0) * hB2 T G hT hG

lemma e2 (T G : PowerSeries ℚ) (hT : T ^ 2 - 4 * X ^ 2 * T ^ 3 = 1) (hG : 2 * G = (1 + 2 * X) * T - 1) : (-X + 108 * X ^ 5) * ((-1 + 540 * X ^ 4) * derivative ℚ ((2) * G) + (-X + 108 * X ^ 5) * derivative ℚ (derivative ℚ ((2) * G)))
    = (-8 * X ^ 2 + 32 * X ^ 3 - 1728 * X ^ 6 - 8640 * X ^ 7) + (2 * X + 96 * X ^ 4 - 816 * X ^ 5 - 25920 * X ^ 8 + 33696 * X ^ 9) * T + (16 * X ^ 2 + 3456 * X ^ 7) * T ^ 2 := by
  have h := mod3_d T (T ^ 2) ((2) * G) (-X + 108 * X ^ 5) (-1 + 540 * X ^ 4) (-12 * X ^ 2) (-72 * X ^ 4) (8 * X ^ 2) (-4) (-24 * X ^ 2) (4 - 144 * X ^ 4)
    (-12 * X ^ 2 - 24 * X ^ 3) (-2 * X - 72 * X ^ 4 + 72 * X ^ 5) (8 * X ^ 2 + 16 * X ^ 3) (-24 * X - 72 * X ^ 2) (-2 - 288 * X ^ 3 + 360 * X ^ 4) (16 * X + 48 * X ^ 2) dl0 dl4 dl5 dl6
    (hB1 T G hT hG) (hB2 T G hT hG) (e1 T G hT hG)
  linear_combination h

/-- The second-order equation of H. -/
lemma ode2 (T G : PowerSeries ℚ) (hT : T ^ 2 - 4 * X ^ 2 * T ^ 3 = 1) (hG : 2 * G = (1 + 2 * X) * T - 1) : (-X - 4 * X ^ 2 - 4 * X ^ 3 + 108 * X ^ 5 + 432 * X ^ 6 + 432 * X ^ 7) * derivative ℚ (derivative ℚ ((2) * G)) + (-3 - 8 * X - 4 * X ^ 2 + 540 * X ^ 4 + 1728 * X ^ 5 + 1296 * X ^ 6) * derivative ℚ ((2) * G)
    + (6 + 4 * X + 240 * X ^ 3 - 120 * X ^ 4 - 336 * X ^ 5) * ((2) * G) = -6 - 20 * X - 96 * X ^ 2 - 432 * X ^ 3 - 8 * X ^ 4 + 336 * X ^ 5 := by
  have hm : (X ^ 3 * (-8 + 864 * X ^ 4)) * ((-X - 4 * X ^ 2 - 4 * X ^ 3 + 108 * X ^ 5 + 432 * X ^ 6 + 432 * X ^ 7) * derivative ℚ (derivative ℚ ((2) * G)) + (-3 - 8 * X - 4 * X ^ 2 + 540 * X ^ 4 + 1728 * X ^ 5 + 1296 * X ^ 6) * derivative ℚ ((2) * G)
      + (6 + 4 * X + 240 * X ^ 3 - 120 * X ^ 4 - 336 * X ^ 5) * ((2) * G) - (-6 - 20 * X - 96 * X ^ 2 - 432 * X ^ 3 - 8 * X ^ 4 + 336 * X ^ 5)) = 0 := by
    linear_combination (-48 * X ^ 3 - 32 * X ^ 4 - 1920 * X ^ 6 + 6144 * X ^ 7 + 6144 * X ^ 8 + 207360 * X ^ 10 - 103680 * X ^ 11 - 290304 * X ^ 12) * e0 T G hT hG + (-16 * X ^ 2 - 32 * X ^ 3 - 3456 * X ^ 7 - 6912 * X ^ 8) * e1 T G hT hG + (8 * X ^ 2 + 32 * X ^ 3 + 32 * X ^ 4) * e2 T G hT hG
  have := (mul_eq_zero.mp hm).resolve_left nz_c
  linear_combination this

lemma dH_eq (G : PowerSeries ℚ) : derivative ℚ ((2) * G)
    = (0) * G + (2) * derivative ℚ G := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma ddH_eq (G : PowerSeries ℚ) : derivative ℚ (derivative ℚ ((2) * G))
    = (0) * G + (0) * derivative ℚ G + (2) * derivative ℚ (derivative ℚ G) := by
  rw [dH_eq]
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

/-- The derived differential equation of G. -/
lemma hZ (T G : PowerSeries ℚ) (hT : T ^ 2 - 4 * X ^ 2 * T ^ 3 = 1) (hG : 2 * G = (1 + 2 * X) * T - 1) : (12 + 8 * X + 480 * X ^ 3 - 240 * X ^ 4 - 672 * X ^ 5) * G + (-6 - 16 * X - 8 * X ^ 2 + 1080 * X ^ 4 + 3456 * X ^ 5 + 2592 * X ^ 6) * derivative ℚ G + (-2 * X - 8 * X ^ 2 - 8 * X ^ 3 + 216 * X ^ 5 + 864 * X ^ 6 + 864 * X ^ 7) * derivative ℚ (derivative ℚ G) = -6 - 20 * X - 96 * X ^ 2 - 432 * X ^ 3 - 8 * X ^ 4 + 336 * X ^ 5 := by
  have h := ode2 T G hT hG
  rw [ddH_eq, dH_eq] at h
  linear_combination h

/-- The differential equation in the form of the stated recurrence. -/
lemma hT3 (T G : PowerSeries ℚ) (hT : T ^ 2 - 4 * X ^ 2 * T ^ 3 = 1) (hG : 2 * G = (1 + 2 * X) * T - 1) : (-360 * X - 96 * X ^ 2 + 4416 * X ^ 3 - 3024 * X ^ 4) * G + (180 * X + 408 * X ^ 2 - 2112 * X ^ 3 + 6816 * X ^ 4 - 10176 * X ^ 5) * derivative ℚ G + (-312 * X ^ 2 + 324 * X ^ 3 - 648 * X ^ 4 + 1296 * X ^ 5 - 63192 * X ^ 6) * derivative ℚ (derivative ℚ G) + (22 * X ^ 3 - 27216 * X ^ 7) * derivative ℚ (derivative ℚ (derivative ℚ G)) + (23 * X ^ 4 - 2484 * X ^ 8) * derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))) - (180 * X - 216 * X ^ 2 - 3504 * X ^ 3 + 1512 * X ^ 4) = 0 := by
  have h0 := hZ T G hT hG
  have hp1 : (12 + 8 * X + 480 * X ^ 3 - 240 * X ^ 4 - 672 * X ^ 5) * G + (-6 - 16 * X - 8 * X ^ 2 + 1080 * X ^ 4 + 3456 * X ^ 5 + 2592 * X ^ 6) * derivative ℚ G + (-2 * X - 8 * X ^ 2 - 8 * X ^ 3 + 216 * X ^ 5 + 864 * X ^ 6 + 864 * X ^ 7) * derivative ℚ (derivative ℚ G) + (0) * derivative ℚ (derivative ℚ (derivative ℚ G)) = -6 - 20 * X - 96 * X ^ 2 - 432 * X ^ 3 - 8 * X ^ 4 + 336 * X ^ 5 := by linear_combination h0
  have h1 := ord3_d G (12 + 8 * X + 480 * X ^ 3 - 240 * X ^ 4 - 672 * X ^ 5) (8 + 1440 * X ^ 2 - 960 * X ^ 3 - 3360 * X ^ 4) (-6 - 16 * X - 8 * X ^ 2 + 1080 * X ^ 4 + 3456 * X ^ 5 + 2592 * X ^ 6) (-16 - 16 * X + 4320 * X ^ 3 + 17280 * X ^ 4 + 15552 * X ^ 5) (-2 * X - 8 * X ^ 2 - 8 * X ^ 3 + 216 * X ^ 5 + 864 * X ^ 6 + 864 * X ^ 7) (-2 - 16 * X - 24 * X ^ 2 + 1080 * X ^ 4 + 5184 * X ^ 5 + 6048 * X ^ 6) (0) (0) (-6 - 20 * X - 96 * X ^ 2 - 432 * X ^ 3 - 8 * X ^ 4 + 336 * X ^ 5) (-20 - 192 * X - 1296 * X ^ 2 - 32 * X ^ 3 + 1680 * X ^ 4) dl8 dl9 dl10 dl3 dl11 hp1
  have hp2 : (8 + 1440 * X ^ 2 - 960 * X ^ 3 - 3360 * X ^ 4) * G + (-4 - 8 * X + 4800 * X ^ 3 + 17040 * X ^ 4 + 14880 * X ^ 5) * derivative ℚ G + (-8 - 32 * X - 32 * X ^ 2 + 2160 * X ^ 4 + 8640 * X ^ 5 + 8640 * X ^ 6) * derivative ℚ (derivative ℚ G) + (-2 * X - 8 * X ^ 2 - 8 * X ^ 3 + 216 * X ^ 5 + 864 * X ^ 6 + 864 * X ^ 7) * derivative ℚ (derivative ℚ (derivative ℚ G)) = -20 - 192 * X - 1296 * X ^ 2 - 32 * X ^ 3 + 1680 * X ^ 4 := by linear_combination h1
  have h2 := ord3_d G (8 + 1440 * X ^ 2 - 960 * X ^ 3 - 3360 * X ^ 4) (2880 * X - 2880 * X ^ 2 - 13440 * X ^ 3) (-4 - 8 * X + 4800 * X ^ 3 + 17040 * X ^ 4 + 14880 * X ^ 5) (-8 + 14400 * X ^ 2 + 68160 * X ^ 3 + 74400 * X ^ 4) (-8 - 32 * X - 32 * X ^ 2 + 2160 * X ^ 4 + 8640 * X ^ 5 + 8640 * X ^ 6) (-32 - 64 * X + 8640 * X ^ 3 + 43200 * X ^ 4 + 51840 * X ^ 5) (-2 * X - 8 * X ^ 2 - 8 * X ^ 3 + 216 * X ^ 5 + 864 * X ^ 6 + 864 * X ^ 7) (-2 - 16 * X - 24 * X ^ 2 + 1080 * X ^ 4 + 5184 * X ^ 5 + 6048 * X ^ 6) (-20 - 192 * X - 1296 * X ^ 2 - 32 * X ^ 3 + 1680 * X ^ 4) (-192 - 2592 * X - 96 * X ^ 2 + 6720 * X ^ 3) dl12 dl13 dl14 dl10 dl15 hp2
  have hm : (X ^ 0 * (2 + 12 * X + 24 * X ^ 2 + 16 * X ^ 3)) * ((-360 * X - 96 * X ^ 2 + 4416 * X ^ 3 - 3024 * X ^ 4) * G + (180 * X + 408 * X ^ 2 - 2112 * X ^ 3 + 6816 * X ^ 4 - 10176 * X ^ 5) * derivative ℚ G + (-312 * X ^ 2 + 324 * X ^ 3 - 648 * X ^ 4 + 1296 * X ^ 5 - 63192 * X ^ 6) * derivative ℚ (derivative ℚ G) + (22 * X ^ 3 - 27216 * X ^ 7) * derivative ℚ (derivative ℚ (derivative ℚ G)) + (23 * X ^ 4 - 2484 * X ^ 8) * derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))) - (180 * X - 216 * X ^ 2 - 3504 * X ^ 3 + 1512 * X ^ 4)) = 0 := by
    linear_combination (-60 * X - 398 * X ^ 2) * h0 + (93 * X ^ 2 + 278 * X ^ 3) * h1 + (-23 * X ^ 3 - 46 * X ^ 4) * h2
  exact (mul_eq_zero.mp hm).resolve_left nz_g

lemma hTC (T G : PowerSeries ℚ) (hT : T ^ 2 - 4 * X ^ 2 * T ^ 3 = 1) (hG : 2 * G = (1 + 2 * X) * T - 1) : C (-360 : ℚ) * (X ^ 1 * (G)) + C (-96 : ℚ) * (X ^ 2 * (G)) + C (4416 : ℚ) * (X ^ 3 * (G)) + C (-3024 : ℚ) * (X ^ 4 * (G)) + C (398 : ℚ) * (X ^ 0 * (X * derivative ℚ G)) + C (84 : ℚ) * (X ^ 1 * (X * derivative ℚ G)) + C (-1464 : ℚ) * (X ^ 2 * (X * derivative ℚ G)) + C (5520 : ℚ) * (X ^ 3 * (X * derivative ℚ G)) + C (13488 : ℚ) * (X ^ 4 * (X * derivative ℚ G)) + C (-125 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) + C (324 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) + C (-648 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) + C (1296 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ G))) + C (-8868 : ℚ) * (X ^ 4 * (X * derivative ℚ (X * derivative ℚ G))) + C (-116 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (-12312 : ℚ) * (X ^ 4 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (23 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) + C (-2484 : ℚ) * (X ^ 4 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) - (C (180 : ℚ) * X ^ 1 + C (-216 : ℚ) * X ^ 2 + C (-3504 : ℚ) * X ^ 3 + C (1512 : ℚ) * X ^ 4) = 0 := by
  have h := hT3 T G hT hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h + (-125 + 324 * X - 648 * X ^ 2 + 1296 * X ^ 3 - 8868 * X ^ 4) * theta2 G + (-116 - 12312 * X ^ 4) * theta3 G + (23 - 2484 * X ^ 4) * theta4 G

lemma hrec (T G : PowerSeries ℚ) (hT : T ^ 2 - 4 * X ^ 2 * T ^ 3 = 1) (hG : 2 * G = (1 + 2 * X) * T - 1) (N : ℕ) : ((398) * ((N : ℚ) + 5) ^ 1 + (-125) * ((N : ℚ) + 5) ^ 2 + (-116) * ((N : ℚ) + 5) ^ 3 + (23) * ((N : ℚ) + 5) ^ 4) * coeff (N + 5) G + ((-120) * ((N : ℚ) + 5) ^ 0 + (-564) * ((N : ℚ) + 5) ^ 1 + (324) * ((N : ℚ) + 5) ^ 2) * coeff (N + 4) G + ((240) * ((N : ℚ) + 5) ^ 0 + (1128) * ((N : ℚ) + 5) ^ 1 + (-648) * ((N : ℚ) + 5) ^ 2) * coeff (N + 3) G + ((-480) * ((N : ℚ) + 5) ^ 0 + (-2256) * ((N : ℚ) + 5) ^ 1 + (1296) * ((N : ℚ) + 5) ^ 2) * coeff (N + 2) G + ((-46800) * ((N : ℚ) + 5) ^ 0 + (129360) * ((N : ℚ) + 5) ^ 1 + (-99588) * ((N : ℚ) + 5) ^ 2 + (27432) * ((N : ℚ) + 5) ^ 3 + (-2484) * ((N : ℚ) + 5) ^ 4) * coeff (N + 1) G = 0 := by
  have h := congrArg (coeff (N + 5)) (hTC T G hT hG)
  have e1_0 : coeff (N + 5) (X ^ 1 * (G)) = ((N : ℚ) + 4) ^ 0 * coeff (N + 4) G := by
    rw [show N + 5 = N + 4 + 1 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e2_0 : coeff (N + 5) (X ^ 2 * (G)) = ((N : ℚ) + 3) ^ 0 * coeff (N + 3) G := by
    rw [show N + 5 = N + 3 + 2 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e3_0 : coeff (N + 5) (X ^ 3 * (G)) = ((N : ℚ) + 2) ^ 0 * coeff (N + 2) G := by
    rw [show N + 5 = N + 2 + 3 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e4_0 : coeff (N + 5) (X ^ 4 * (G)) = ((N : ℚ) + 1) ^ 0 * coeff (N + 1) G := by
    rw [show N + 5 = N + 1 + 4 from rfl, coeff_X_pow_mul]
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
  have e0_3 : coeff (N + 5) (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 5) ^ 3 * coeff (N + 5) G := by
    rw [show N + 5 = N + 5 + 0 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e4_3 : coeff (N + 5) (X ^ 4 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 1) ^ 3 * coeff (N + 1) G := by
    rw [show N + 5 = N + 1 + 4 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e0_4 : coeff (N + 5) (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) = ((N : ℚ) + 5) ^ 4 * coeff (N + 5) G := by
    rw [show N + 5 = N + 5 + 0 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e4_4 : coeff (N + 5) (X ^ 4 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) = ((N : ℚ) + 1) ^ 4 * coeff (N + 1) G := by
    rw [show N + 5 = N + 1 + 4 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have s1 : coeff (N + 5) (X ^ 1 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s2 : coeff (N + 5) (X ^ 2 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s3 : coeff (N + 5) (X ^ 3 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s4 : coeff (N + 5) (X ^ 4 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [map_add, map_sub, coeff_C_mul, e1_0, e2_0, e3_0, e4_0, e0_1, e1_1, e2_1, e3_1, e4_1, e0_2, e1_2, e2_2, e3_2, e4_2, e0_3, e4_3, e0_4, e4_4, s1, s2, s3, s4, map_zero, mul_zero, sub_zero, add_zero] at h
  linear_combination h

end OMA.P089073

theorem OMA.solution : type_of% @OMA.S_oeis_a089073.main := by
  intro T G hT _ hG n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 5 := ⟨n - 5, by omega⟩
  have h := OMA.P089073.hrec T G hT hG N
  have t1 : N + 5 - 1 = N + 4 := by omega
  have t2 : N + 5 - 2 = N + 3 := by omega
  have t3 : N + 5 - 3 = N + 2 := by omega
  have t4 : N + 5 - 4 = N + 1 := by omega
  simp only [t1, t2, t3, t4]
  push_cast
  linear_combination h
