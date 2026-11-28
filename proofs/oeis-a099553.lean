import OMAStatements.S_oeis_a099553
import Mathlib

namespace OMA.P099553

open PowerSeries

lemma dOfNat (m : ℕ) [m.AtLeastTwo] : derivative ℚ (ofNat(m) : PowerSeries ℚ) = 0 := by
  rw [← Nat.cast_ofNat (R := PowerSeries ℚ)]
  exact Derivation.map_natCast _ _

/-- Differentiating a relation in a module closed under K d/dx. -/
lemma modk_d (B1 B2 B3 Q K a b c d a' b' c' d' m10 m11 m12 m13 m20 m21 m22 m23 m30 m31 m32 m33 : PowerSeries ℚ)
    (ha : derivative ℚ a = a') (hb : derivative ℚ b = b') (hc : derivative ℚ c = c') (hd : derivative ℚ d = d')
    (h1 : K * derivative ℚ B1 = m10 + m11 * B1 + m12 * B2 + m13 * B3) (h2 : K * derivative ℚ B2 = m20 + m21 * B1 + m22 * B2 + m23 * B3) (h3 : K * derivative ℚ B3 = m30 + m31 * B1 + m32 * B2 + m33 * B3)
    (e : Q = a + b * B1 + c * B2 + d * B3) :
    K * derivative ℚ Q = (a' * K + b * m10 + c * m20 + d * m30) + (b' * K + b * m11 + c * m21 + d * m31) * B1 + (c' * K + b * m12 + c * m22 + d * m32) * B2 + (d' * K + b * m13 + c * m23 + d * m33) * B3 := by
  have h := congrArg (derivative ℚ) e
  simp only [map_add, Derivation.leibniz, smul_eq_mul] at h
  rw [ha, hb, hc, hd] at h
  linear_combination K * h + b * h1 + c * h2 + d * h3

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

lemma dl0 : derivative ℚ (-108 * X + 568 * X ^ 2 + 1568 * X ^ 3 : PowerSeries ℚ) = -108 + 1136 * X + 4704 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl1 : derivative ℚ (-48 - 336 * X : PowerSeries ℚ) = -336 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl2 : derivative ℚ (18 + 174 * X - 1176 * X ^ 2 + 4116 * X ^ 3 : PowerSeries ℚ) = 174 - 2352 * X + 12348 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl3 : derivative ℚ (162 * X - 1281 * X ^ 2 - 2478 * X ^ 3 + 16464 * X ^ 4 : PowerSeries ℚ) = 162 - 2562 * X - 7434 * X ^ 2 + 65856 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl4 : derivative ℚ (81 * X ^ 2 - 804 * X ^ 3 + 812 * X ^ 4 + 5488 * X ^ 5 : PowerSeries ℚ) = 162 * X - 2412 * X ^ 2 + 3248 * X ^ 3 + 27440 * X ^ 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl5 : derivative ℚ (1512 * X ^ 2 - 4116 * X ^ 3 : PowerSeries ℚ) = 3024 * X - 12348 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl6 : derivative ℚ (0 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl7 : derivative ℚ (1 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl8 : derivative ℚ (-400 * X ^ 3 : PowerSeries ℚ) = -1200 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl9 : derivative ℚ (76 + 688 * X + 1712 * X ^ 2 : PowerSeries ℚ) = 688 + 3424 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl10 : derivative ℚ (232 + 704 * X : PowerSeries ℚ) = 704 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl11 : derivative ℚ (160 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl12 : derivative ℚ (108000 * X ^ 3 - 995200 * X ^ 4 - 2822400 * X ^ 5 : PowerSeries ℚ) = 324000 * X ^ 2 - 3980800 * X ^ 3 - 14112000 * X ^ 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl13 : derivative ℚ (-3024 + 86272 * X + 986560 * X ^ 2 + 4601728 * X ^ 3 + 6635776 * X ^ 4 : PowerSeries ℚ) = 86272 + 1973120 * X + 13805184 * X ^ 2 + 26543104 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl14 : derivative ℚ (-9504 + 264928 * X + 1790080 * X ^ 2 + 2684416 * X ^ 3 : PowerSeries ℚ) = 264928 + 3580160 * X + 8053248 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl15 : derivative ℚ (-6912 + 207232 * X + 602112 * X ^ 2 : PowerSeries ℚ) = 207232 + 1204224 * X := by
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

lemma nz_wu : (729 - 10584 * X + 38416 * X ^ 2 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_w : (X ^ 0 * (729 - 10584 * X + 38416 * X ^ 2) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_wu

lemma nz_cu : (-1289945088 + 20352466944 * X - 50854625280 * X ^ 2 - 403326894080 * X ^ 3 + 738333818880 * X ^ 4 + 4290043183104 * X ^ 5 + 3947645370368 * X ^ 6 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_c : (X ^ 1 * (-1289945088 + 20352466944 * X - 50854625280 * X ^ 2 - 403326894080 * X ^ 3 + 738333818880 * X ^ 4 + 4290043183104 * X ^ 5 + 3947645370368 * X ^ 6) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_cu

lemma nz_gu : (-3 + 14 * X : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_g : (X ^ 0 * (-3 + 14 * X) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_gu

lemma nz_2u : (1 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_2 : (X ^ 0 * (1) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_2u

lemma nz_3u : (1 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_3 : (X ^ 0 * (1) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_3u

/-- The derivative of T in the module spanned by the powers of T. -/
lemma hB1 (T G : PowerSeries ℚ) (hT : 8 * T ^ 4 + (32 * X + 12) * T ^ 3 + (48 * X ^ 2 + 23 * X + 6) * T ^ 2 + (32 * X ^ 3 + 10 * X ^ 2 - 10 * X + 1) * T + X ^ 3 * (8 * X - 1) = 0) (hG : G = T) : (-108 * X + 568 * X ^ 2 + 1568 * X ^ 3) * derivative ℚ T = (-400 * X ^ 3) + (76 + 688 * X + 1712 * X ^ 2) * T + (232 + 704 * X) * T ^ 2 + (160) * T ^ 3 := by
  have h := congrArg (derivative ℚ) hT
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, dOfNat, Derivation.map_natCast, Derivation.map_one_eq_zero,
    Nat.reduceSub, pow_one] at h
  have hm : (X ^ 0 * (729 - 10584 * X + 38416 * X ^ 2)) * ((-108 * X + 568 * X ^ 2 + 1568 * X ^ 3) * derivative ℚ T - ((-400 * X ^ 3) + (76 + 688 * X + 1712 * X ^ 2) * T + (232 + 704 * X) * T ^ 2 + (160) * T ^ 3)) = 0 := by
    linear_combination (-10800 * T - 35424 * T ^ 2 - 27648 * T ^ 3 - 78732 * X - 870992 * X * T - 1623200 * X * T ^ 2 - 980672 * X * T ^ 3 + 769824 * X ^ 2 - 3679272 * X ^ 2 * T - 4920832 * X ^ 2 * T ^ 2 - 570752 * X ^ 2 * T ^ 3 - 521208 * X ^ 3 - 7377104 * X ^ 3 * T - 1712256 * X ^ 3 * T ^ 2 - 3436944 * X ^ 4 - 1712256 * X ^ 4 * T - 570752 * X ^ 5) * h + (-55404 + 10800 * derivative ℚ T + 55296 * T + 100224 * T * derivative ℚ T + 110592 * T ^ 2 + 110592 * T ^ 2 * derivative ℚ T - 1038528 * X + 1815776 * X * derivative ℚ T + 3317608 * X * T + 4911200 * X * T * derivative ℚ T + 3922688 * X * T ^ 2 + 3922688 * X * T ^ 2 * derivative ℚ T + 2523368 * X ^ 2 + 7510896 * X ^ 2 * derivative ℚ T + 13977040 * X ^ 2 * T + 14904512 * X ^ 2 * T * derivative ℚ T + 2283008 * X ^ 2 * T ^ 2 + 2283008 * X ^ 2 * T ^ 2 * derivative ℚ T + 13819120 * X ^ 3 + 14746592 * X ^ 3 * derivative ℚ T + 4566016 * X ^ 3 * T + 4566016 * X ^ 3 * T * derivative ℚ T + 2283008 * X ^ 4 + 2283008 * X ^ 4 * derivative ℚ T) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_w
  linear_combination this

lemma hB2 (T G : PowerSeries ℚ) (hT : 8 * T ^ 4 + (32 * X + 12) * T ^ 3 + (48 * X ^ 2 + 23 * X + 6) * T ^ 2 + (32 * X ^ 3 + 10 * X ^ 2 - 10 * X + 1) * T + X ^ 3 * (8 * X - 1) = 0) (hG : G = T) : (-108 * X + 568 * X ^ 2 + 1568 * X ^ 3) * derivative ℚ (T ^ 2) = (40 * X ^ 3 - 320 * X ^ 4) + (-40 + 400 * X - 400 * X ^ 2 - 2080 * X ^ 3) * T + (-88 + 456 * X + 1504 * X ^ 2) * T ^ 2 + (-16 + 128 * X) * T ^ 3 := by
  have hd : derivative ℚ (T ^ 2) = 2 * T ^ 1 * derivative ℚ T := by
    rw [Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.reduceSub, pow_one]
    try push_cast
    try ring
  rw [hd]
  have hm : (X ^ 0 * (1)) * ((-108 * X + 568 * X ^ 2 + 1568 * X ^ 3) * (2 * T ^ 1 * derivative ℚ T) - ((40 * X ^ 3 - 320 * X ^ 4) + (-40 + 400 * X - 400 * X ^ 2 - 2080 * X ^ 3) * T + (-88 + 456 * X + 1504 * X ^ 2) * T ^ 2 + (-16 + 128 * X) * T ^ 3)) = 0 := by
    linear_combination (2 * T) * hB1 T G hT hG + (40) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_2
  linear_combination this

lemma hB3 (T G : PowerSeries ℚ) (hT : 8 * T ^ 4 + (32 * X + 12) * T ^ 3 + (48 * X ^ 2 + 23 * X + 6) * T ^ 2 + (32 * X ^ 3 + 10 * X ^ 2 - 10 * X + 1) * T + X ^ 3 * (8 * X - 1) = 0) (hG : G = T) : (-108 * X + 568 * X ^ 2 + 1568 * X ^ 3) * derivative ℚ (T ^ 3) = (-3 * X ^ 3 + 48 * X ^ 4 - 192 * X ^ 5) + (3 - 54 * X + 270 * X ^ 2 - 84 * X ^ 3 - 1248 * X ^ 4) * T + (-42 + 525 * X - 1008 * X ^ 2 - 4272 * X ^ 3) * T ^ 2 + (-96 + 492 * X + 1488 * X ^ 2) * T ^ 3 := by
  have hd : derivative ℚ (T ^ 3) = 3 * T ^ 2 * derivative ℚ T := by
    rw [Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.reduceSub, pow_one]
    try push_cast
    try ring
  rw [hd]
  have hm : (X ^ 0 * (1)) * ((-108 * X + 568 * X ^ 2 + 1568 * X ^ 3) * (3 * T ^ 2 * derivative ℚ T) - ((-3 * X ^ 3 + 48 * X ^ 4 - 192 * X ^ 5) + (3 - 54 * X + 270 * X ^ 2 - 84 * X ^ 3 - 1248 * X ^ 4) * T + (-42 + 525 * X - 1008 * X ^ 2 - 4272 * X ^ 3) * T ^ 2 + (-96 + 492 * X + 1488 * X ^ 2) * T ^ 3)) = 0 := by
    linear_combination (3 * T ^ 2) * hB1 T G hT hG + (-3 + 60 * T + 24 * X) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_3
  linear_combination this

/-- The generating function in the module spanned by the powers of T. -/
lemma e0 (T G : PowerSeries ℚ) (hT : 8 * T ^ 4 + (32 * X + 12) * T ^ 3 + (48 * X ^ 2 + 23 * X + 6) * T ^ 2 + (32 * X ^ 3 + 10 * X ^ 2 - 10 * X + 1) * T + X ^ 3 * (8 * X - 1) = 0) (hG : G = T) : ((1) * G) = (0) + (1) * T + (0) * T ^ 2 + (0) * T ^ 3 := by
  have hm : (X ^ 0 * (1)) * (((1) * G) - ((0) + (1) * T + (0) * T ^ 2 + (0) * T ^ 3)) = 0 := by
    linear_combination (1) * hG + (0) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_f
  linear_combination this

lemma e1 (T G : PowerSeries ℚ) (hT : 8 * T ^ 4 + (32 * X + 12) * T ^ 3 + (48 * X ^ 2 + 23 * X + 6) * T ^ 2 + (32 * X ^ 3 + 10 * X ^ 2 - 10 * X + 1) * T + X ^ 3 * (8 * X - 1) = 0) (hG : G = T) : ((-108 * X + 568 * X ^ 2 + 1568 * X ^ 3) * derivative ℚ ((1) * G)) = (-400 * X ^ 3) + (76 + 688 * X + 1712 * X ^ 2) * T + (232 + 704 * X) * T ^ 2 + (160) * T ^ 3 := by
  have h := modk_d T (T ^ 2) (T ^ 3) ((1) * G) (-108 * X + 568 * X ^ 2 + 1568 * X ^ 3) (0) (1) (0) (0) (0) (0) (0) (0) (-400 * X ^ 3) (76 + 688 * X + 1712 * X ^ 2) (232 + 704 * X) (160) (40 * X ^ 3 - 320 * X ^ 4) (-40 + 400 * X - 400 * X ^ 2 - 2080 * X ^ 3) (-88 + 456 * X + 1504 * X ^ 2) (-16 + 128 * X) (-3 * X ^ 3 + 48 * X ^ 4 - 192 * X ^ 5) (3 - 54 * X + 270 * X ^ 2 - 84 * X ^ 3 - 1248 * X ^ 4) (-42 + 525 * X - 1008 * X ^ 2 - 4272 * X ^ 3) (-96 + 492 * X + 1488 * X ^ 2)
    dl6 dl7 dl6 dl6 (hB1 T G hT hG) (hB2 T G hT hG) (hB3 T G hT hG) (e0 T G hT hG)
  linear_combination h

lemma e2 (T G : PowerSeries ℚ) (hT : 8 * T ^ 4 + (32 * X + 12) * T ^ 3 + (48 * X ^ 2 + 23 * X + 6) * T ^ 2 + (32 * X ^ 3 + 10 * X ^ 2 - 10 * X + 1) * T + X ^ 3 * (8 * X - 1) = 0) (hG : G = T) : ((-108 * X + 568 * X ^ 2 + 1568 * X ^ 3) * derivative ℚ ((-108 * X + 568 * X ^ 2 + 1568 * X ^ 3) * derivative ℚ ((1) * G))) = (108000 * X ^ 3 - 995200 * X ^ 4 - 2822400 * X ^ 5) + (-3024 + 86272 * X + 986560 * X ^ 2 + 4601728 * X ^ 3 + 6635776 * X ^ 4) * T + (-9504 + 264928 * X + 1790080 * X ^ 2 + 2684416 * X ^ 3) * T ^ 2 + (-6912 + 207232 * X + 602112 * X ^ 2) * T ^ 3 := by
  have h := modk_d T (T ^ 2) (T ^ 3) ((-108 * X + 568 * X ^ 2 + 1568 * X ^ 3) * derivative ℚ ((1) * G)) (-108 * X + 568 * X ^ 2 + 1568 * X ^ 3) (-400 * X ^ 3) (76 + 688 * X + 1712 * X ^ 2) (232 + 704 * X) (160) (-1200 * X ^ 2) (688 + 3424 * X) (704) (0) (-400 * X ^ 3) (76 + 688 * X + 1712 * X ^ 2) (232 + 704 * X) (160) (40 * X ^ 3 - 320 * X ^ 4) (-40 + 400 * X - 400 * X ^ 2 - 2080 * X ^ 3) (-88 + 456 * X + 1504 * X ^ 2) (-16 + 128 * X) (-3 * X ^ 3 + 48 * X ^ 4 - 192 * X ^ 5) (3 - 54 * X + 270 * X ^ 2 - 84 * X ^ 3 - 1248 * X ^ 4) (-42 + 525 * X - 1008 * X ^ 2 - 4272 * X ^ 3) (-96 + 492 * X + 1488 * X ^ 2)
    dl8 dl9 dl10 dl11 (hB1 T G hT hG) (hB2 T G hT hG) (hB3 T G hT hG) (e1 T G hT hG)
  linear_combination h

lemma e3 (T G : PowerSeries ℚ) (hT : 8 * T ^ 4 + (32 * X + 12) * T ^ 3 + (48 * X ^ 2 + 23 * X + 6) * T ^ 2 + (32 * X ^ 3 + 10 * X ^ 2 - 10 * X + 1) * T + X ^ 3 * (8 * X - 1) = 0) (hG : G = T) : ((-108 * X + 568 * X ^ 2 + 1568 * X ^ 3) * derivative ℚ ((-108 * X + 568 * X ^ 2 + 1568 * X ^ 3) * derivative ℚ ((-108 * X + 568 * X ^ 2 + 1568 * X ^ 3) * derivative ℚ ((1) * G)))) = (-34141824 * X ^ 3 + 592134528 * X ^ 4 - 627296256 * X ^ 5 - 16574537728 * X ^ 6 - 25756545024 * X ^ 7) + (129600 - 18244992 * X - 8018688 * X ^ 2 + 1487700736 * X ^ 3 + 13388313088 * X ^ 4 + 44060248064 * X ^ 5 + 46645014528 * X ^ 6) * T + (425088 - 50706048 * X + 92900736 * X ^ 2 + 4456572928 * X ^ 3 + 17391202304 * X ^ 4 + 18764218368 * X ^ 5) * T ^ 2 + (331776 - 37327872 * X + 184641024 * X ^ 2 + 2535995392 * X ^ 3 + 4189495296 * X ^ 4) * T ^ 3 := by
  have h := modk_d T (T ^ 2) (T ^ 3) ((-108 * X + 568 * X ^ 2 + 1568 * X ^ 3) * derivative ℚ ((-108 * X + 568 * X ^ 2 + 1568 * X ^ 3) * derivative ℚ ((1) * G))) (-108 * X + 568 * X ^ 2 + 1568 * X ^ 3) (108000 * X ^ 3 - 995200 * X ^ 4 - 2822400 * X ^ 5) (-3024 + 86272 * X + 986560 * X ^ 2 + 4601728 * X ^ 3 + 6635776 * X ^ 4) (-9504 + 264928 * X + 1790080 * X ^ 2 + 2684416 * X ^ 3) (-6912 + 207232 * X + 602112 * X ^ 2) (324000 * X ^ 2 - 3980800 * X ^ 3 - 14112000 * X ^ 4) (86272 + 1973120 * X + 13805184 * X ^ 2 + 26543104 * X ^ 3) (264928 + 3580160 * X + 8053248 * X ^ 2) (207232 + 1204224 * X) (-400 * X ^ 3) (76 + 688 * X + 1712 * X ^ 2) (232 + 704 * X) (160) (40 * X ^ 3 - 320 * X ^ 4) (-40 + 400 * X - 400 * X ^ 2 - 2080 * X ^ 3) (-88 + 456 * X + 1504 * X ^ 2) (-16 + 128 * X) (-3 * X ^ 3 + 48 * X ^ 4 - 192 * X ^ 5) (3 - 54 * X + 270 * X ^ 2 - 84 * X ^ 3 - 1248 * X ^ 4) (-42 + 525 * X - 1008 * X ^ 2 - 4272 * X ^ 3) (-96 + 492 * X + 1488 * X ^ 2)
    dl12 dl13 dl14 dl15 (hB1 T G hT hG) (hB2 T G hT hG) (hB3 T G hT hG) (e2 T G hT hG)
  linear_combination h

/-- The derived differential equation of G. -/
lemma hZ (T G : PowerSeries ℚ) (hT : 8 * T ^ 4 + (32 * X + 12) * T ^ 3 + (48 * X ^ 2 + 23 * X + 6) * T ^ 2 + (32 * X ^ 3 + 10 * X ^ 2 - 10 * X + 1) * T + X ^ 3 * (8 * X - 1) = 0) (hG : G = T) : (-48 - 336 * X) * G + (18 + 174 * X - 1176 * X ^ 2 + 4116 * X ^ 3) * derivative ℚ G + (162 * X - 1281 * X ^ 2 - 2478 * X ^ 3 + 16464 * X ^ 4) * derivative ℚ (derivative ℚ G) + (81 * X ^ 2 - 804 * X ^ 3 + 812 * X ^ 4 + 5488 * X ^ 5) * derivative ℚ (derivative ℚ (derivative ℚ G)) = 1512 * X ^ 2 - 4116 * X ^ 3 := by
  have h : (61917364224 * X - 543496863744 * X ^ 2 - 4397406879744 * X ^ 3 + 36446845009920 * X ^ 4 + 100077813104640 * X ^ 5 - 454002235932672 * X ^ 6 - 1630941487300608 * X ^ 7 - 1326408844443648 * X ^ 8) * ((1) * G) + (214990848 - 4088807424 * X + 156026142720 * X ^ 2 - 967771422720 * X ^ 3 - 3084712673280 * X ^ 4 + 12468837154816 * X ^ 5 + 52799756828672 * X ^ 6 + 51812845486080 * X ^ 7) * ((-108 * X + 568 * X ^ 2 + 1568 * X ^ 3) * derivative ℚ ((1) * G)) + (8957952 - 313528320 * X + 1693777920 * X ^ 2 + 5286543360 * X ^ 3 - 25288704000 * X ^ 4 - 52870250496 * X ^ 5) * ((-108 * X + 568 * X ^ 2 + 1568 * X ^ 3) * derivative ℚ ((-108 * X + 568 * X ^ 2 + 1568 * X ^ 3) * derivative ℚ ((1) * G))) + (82944 - 823296 * X + 831488 * X ^ 2 + 5619712 * X ^ 3) * ((-108 * X + 568 * X ^ 2 + 1568 * X ^ 3) * derivative ℚ ((-108 * X + 568 * X ^ 2 + 1568 * X ^ 3) * derivative ℚ ((-108 * X + 568 * X ^ 2 + 1568 * X ^ 3) * derivative ℚ ((1) * G)))) = -1950396973056 * X ^ 3 + 36082344001536 * X ^ 4 - 160662947364864 * X ^ 5 - 400512626196480 * X ^ 6 + 2776454230179840 * X ^ 7 + 3447563294343168 * X ^ 8 - 11688977941659648 * X ^ 9 - 16248508344434688 * X ^ 10 := by
    linear_combination (61917364224 * X - 543496863744 * X ^ 2 - 4397406879744 * X ^ 3 + 36446845009920 * X ^ 4 + 100077813104640 * X ^ 5 - 454002235932672 * X ^ 6 - 1630941487300608 * X ^ 7 - 1326408844443648 * X ^ 8) * e0 T G hT hG + (214990848 - 4088807424 * X + 156026142720 * X ^ 2 - 967771422720 * X ^ 3 - 3084712673280 * X ^ 4 + 12468837154816 * X ^ 5 + 52799756828672 * X ^ 6 + 51812845486080 * X ^ 7) * e1 T G hT hG + (8957952 - 313528320 * X + 1693777920 * X ^ 2 + 5286543360 * X ^ 3 - 25288704000 * X ^ 4 - 52870250496 * X ^ 5) * e2 T G hT hG + (82944 - 823296 * X + 831488 * X ^ 2 + 5619712 * X ^ 3) * e3 T G hT hG
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, dOfNat, Derivation.map_natCast, Derivation.map_one_eq_zero,
    Nat.reduceSub, pow_one] at h
  have hm : (X ^ 1 * (-1289945088 + 20352466944 * X - 50854625280 * X ^ 2 - 403326894080 * X ^ 3 + 738333818880 * X ^ 4 + 4290043183104 * X ^ 5 + 3947645370368 * X ^ 6)) * ((-48 - 336 * X) * G + (18 + 174 * X - 1176 * X ^ 2 + 4116 * X ^ 3) * derivative ℚ G + (162 * X - 1281 * X ^ 2 - 2478 * X ^ 3 + 16464 * X ^ 4) * derivative ℚ (derivative ℚ G) + (81 * X ^ 2 - 804 * X ^ 3 + 812 * X ^ 4 + 5488 * X ^ 5) * derivative ℚ (derivative ℚ (derivative ℚ G)) - (1512 * X ^ 2 - 4116 * X ^ 3)) = 0 := by
    linear_combination h
  have := (mul_eq_zero.mp hm).resolve_left nz_c
  linear_combination this

/-- The differential equation in the form of the stated recurrence. -/
lemma hT3 (T G : PowerSeries ℚ) (hT : 8 * T ^ 4 + (32 * X + 12) * T ^ 3 + (48 * X ^ 2 + 23 * X + 6) * T ^ 2 + (32 * X ^ 3 + 10 * X ^ 2 - 10 * X + 1) * T + X ^ 3 * (8 * X - 1) = 0) (hG : G = T) : (48 * X) * G + (-18 * X - 48 * X ^ 2 - 3528 * X ^ 3) * derivative ℚ G + (138 * X ^ 2 - 2055 * X ^ 3 - 21462 * X ^ 4) * derivative ℚ (derivative ℚ G) + (459 * X ^ 3 - 3209 * X ^ 4 - 14504 * X ^ 5) * derivative ℚ (derivative ℚ (derivative ℚ G)) + (135 * X ^ 4 - 710 * X ^ 5 - 1960 * X ^ 6) * derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))) - (3528 * X ^ 3) = 0 := by
  have h0 := hZ T G hT hG
  have hp1 : (-48 - 336 * X) * G + (18 + 174 * X - 1176 * X ^ 2 + 4116 * X ^ 3) * derivative ℚ G + (162 * X - 1281 * X ^ 2 - 2478 * X ^ 3 + 16464 * X ^ 4) * derivative ℚ (derivative ℚ G) + (81 * X ^ 2 - 804 * X ^ 3 + 812 * X ^ 4 + 5488 * X ^ 5) * derivative ℚ (derivative ℚ (derivative ℚ G)) = 1512 * X ^ 2 - 4116 * X ^ 3 := by linear_combination h0
  have h1 := ord3_d G (-48 - 336 * X) (-336) (18 + 174 * X - 1176 * X ^ 2 + 4116 * X ^ 3) (174 - 2352 * X + 12348 * X ^ 2) (162 * X - 1281 * X ^ 2 - 2478 * X ^ 3 + 16464 * X ^ 4) (162 - 2562 * X - 7434 * X ^ 2 + 65856 * X ^ 3) (81 * X ^ 2 - 804 * X ^ 3 + 812 * X ^ 4 + 5488 * X ^ 5) (162 * X - 2412 * X ^ 2 + 3248 * X ^ 3 + 27440 * X ^ 4) (1512 * X ^ 2 - 4116 * X ^ 3) (3024 * X - 12348 * X ^ 2) dl1 dl2 dl3 dl4 dl5 hp1
  have hm : (X ^ 0 * (-3 + 14 * X)) * ((48 * X) * G + (-18 * X - 48 * X ^ 2 - 3528 * X ^ 3) * derivative ℚ G + (138 * X ^ 2 - 2055 * X ^ 3 - 21462 * X ^ 4) * derivative ℚ (derivative ℚ G) + (459 * X ^ 3 - 3209 * X ^ 4 - 14504 * X ^ 5) * derivative ℚ (derivative ℚ (derivative ℚ G)) + (135 * X ^ 4 - 710 * X ^ 5 - 1960 * X ^ 6) * derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))) - (3528 * X ^ 3)) = 0 := by
    linear_combination (3 * X) * h0 + (-5 * X ^ 2) * h1
  exact (mul_eq_zero.mp hm).resolve_left nz_g

lemma hTC (T G : PowerSeries ℚ) (hT : 8 * T ^ 4 + (32 * X + 12) * T ^ 3 + (48 * X ^ 2 + 23 * X + 6) * T ^ 2 + (32 * X ^ 3 + 10 * X ^ 2 - 10 * X + 1) * T + X ^ 3 * (8 * X - 1) = 0) (hG : G = T) : C (48 : ℚ) * (X ^ 1 * (G)) + C (-48 : ℚ) * (X ^ 0 * (X * derivative ℚ G)) + C (-151 : ℚ) * (X ^ 1 * (X * derivative ℚ G)) + C (686 : ℚ) * (X ^ 2 * (X * derivative ℚ G)) + C (246 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) + C (-238 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) + C (490 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) + C (-351 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (1051 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (-2744 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (135 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) + C (-710 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) + C (-1960 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) - (C (3528 : ℚ) * X ^ 3) = 0 := by
  have h := hT3 T G hT hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h + (246 - 238 * X + 490 * X ^ 2) * theta2 G + (-351 + 1051 * X - 2744 * X ^ 2) * theta3 G + (135 - 710 * X - 1960 * X ^ 2) * theta4 G

lemma hrec (T G : PowerSeries ℚ) (hT : 8 * T ^ 4 + (32 * X + 12) * T ^ 3 + (48 * X ^ 2 + 23 * X + 6) * T ^ 2 + (32 * X ^ 3 + 10 * X ^ 2 - 10 * X + 1) * T + X ^ 3 * (8 * X - 1) = 0) (hG : G = T) (N : ℕ) : ((-48) * ((N : ℚ) + 4) ^ 1 + (246) * ((N : ℚ) + 4) ^ 2 + (-351) * ((N : ℚ) + 4) ^ 3 + (135) * ((N : ℚ) + 4) ^ 4) * coeff (N + 4) G + ((-1800) * ((N : ℚ) + 4) ^ 0 + (6318) * ((N : ℚ) + 4) ^ 1 + (-7651) * ((N : ℚ) + 4) ^ 2 + (3891) * ((N : ℚ) + 4) ^ 3 + (-710) * ((N : ℚ) + 4) ^ 4) * coeff (N + 3) G + ((-8820) * ((N : ℚ) + 4) ^ 0 + (28518) * ((N : ℚ) + 4) ^ 1 + (-30086) * ((N : ℚ) + 4) ^ 2 + (12936) * ((N : ℚ) + 4) ^ 3 + (-1960) * ((N : ℚ) + 4) ^ 4) * coeff (N + 2) G = 0 := by
  have h := congrArg (coeff (N + 4)) (hTC T G hT hG)
  have e1_0 : coeff (N + 4) (X ^ 1 * (G)) = ((N : ℚ) + 3) ^ 0 * coeff (N + 3) G := by
    rw [show N + 4 = N + 3 + 1 from rfl, coeff_X_pow_mul]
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
  have e0_3 : coeff (N + 4) (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 4) ^ 3 * coeff (N + 4) G := by
    rw [show N + 4 = N + 4 + 0 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e1_3 : coeff (N + 4) (X ^ 1 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 3) ^ 3 * coeff (N + 3) G := by
    rw [show N + 4 = N + 3 + 1 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e2_3 : coeff (N + 4) (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 2) ^ 3 * coeff (N + 2) G := by
    rw [show N + 4 = N + 2 + 2 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e0_4 : coeff (N + 4) (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) = ((N : ℚ) + 4) ^ 4 * coeff (N + 4) G := by
    rw [show N + 4 = N + 4 + 0 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e1_4 : coeff (N + 4) (X ^ 1 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) = ((N : ℚ) + 3) ^ 4 * coeff (N + 3) G := by
    rw [show N + 4 = N + 3 + 1 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e2_4 : coeff (N + 4) (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) = ((N : ℚ) + 2) ^ 4 * coeff (N + 2) G := by
    rw [show N + 4 = N + 2 + 2 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have s3 : coeff (N + 4) (X ^ 3 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [map_add, map_sub, coeff_C_mul, e1_0, e0_1, e1_1, e2_1, e0_2, e1_2, e2_2, e0_3, e1_3, e2_3, e0_4, e1_4, e2_4, s3, map_zero, mul_zero, sub_zero, add_zero] at h
  linear_combination h

end OMA.P099553

theorem OMA.solution : type_of% @OMA.S_oeis_a099553.main := by
  intro G _ hT n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 4 := ⟨n - 4, by omega⟩
  have h := OMA.P099553.hrec G G hT rfl N
  have t1 : N + 4 - 1 = N + 3 := by omega
  have t2 : N + 4 - 2 = N + 2 := by omega
  simp only [t1, t2]
  push_cast
  linear_combination h
