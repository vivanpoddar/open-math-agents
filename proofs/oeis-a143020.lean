import OMAStatements.S_oeis_a143020
import Mathlib

namespace OMA.P143020

open PowerSeries

lemma dOfNat (m : ℕ) [m.AtLeastTwo] : derivative ℚ (ofNat(m) : PowerSeries ℚ) = 0 := by
  rw [← Nat.cast_ofNat (R := PowerSeries ℚ)]
  exact Derivation.map_natCast _ _

/-- Differentiating a relation in a module closed under K d/dx. -/
lemma modk_d (B1 B2 Q K a b c a' b' c' m10 m11 m12 m20 m21 m22 : PowerSeries ℚ)
    (ha : derivative ℚ a = a') (hb : derivative ℚ b = b') (hc : derivative ℚ c = c')
    (h1 : K * derivative ℚ B1 = m10 + m11 * B1 + m12 * B2) (h2 : K * derivative ℚ B2 = m20 + m21 * B1 + m22 * B2)
    (e : Q = a + b * B1 + c * B2) :
    K * derivative ℚ Q = (a' * K + b * m10 + c * m20) + (b' * K + b * m11 + c * m21) * B1 + (c' * K + b * m12 + c * m22) * B2 := by
  have h := congrArg (derivative ℚ) e
  simp only [map_add, Derivation.leibniz, smul_eq_mul] at h
  rw [ha, hb, hc] at h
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

lemma dl0 : derivative ℚ (-X + 108 * X ^ 3 : PowerSeries ℚ) = -1 + 324 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl1 : derivative ℚ (4 - 150 * X + 1212 * X ^ 2 - 1932 * X ^ 3 + 1296 * X ^ 4 : PowerSeries ℚ) = -150 + 2424 * X - 5796 * X ^ 2 + 5184 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl2 : derivative ℚ (-4 * X + 918 * X ^ 3 - 6588 * X ^ 4 : PowerSeries ℚ) = -4 + 2754 * X ^ 2 - 26352 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl3 : derivative ℚ (-4 * X ^ 2 + 61 * X ^ 3 + 378 * X ^ 4 - 6588 * X ^ 5 + 5832 * X ^ 6 : PowerSeries ℚ) = -8 * X + 183 * X ^ 2 + 1512 * X ^ 3 - 32940 * X ^ 4 + 34992 * X ^ 5 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl4 : derivative ℚ (0 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl5 : derivative ℚ (-12 * X ^ 2 - 188 * X ^ 3 + 3024 * X ^ 4 : PowerSeries ℚ) = -24 * X - 564 * X ^ 2 + 12096 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl6 : derivative ℚ (-150 + 2424 * X - 5796 * X ^ 2 + 5184 * X ^ 3 : PowerSeries ℚ) = 2424 - 11592 * X + 15552 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl7 : derivative ℚ (-150 * X + 3966 * X ^ 2 - 28284 * X ^ 3 + 1296 * X ^ 4 : PowerSeries ℚ) = -150 + 7932 * X - 84852 * X ^ 2 + 5184 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl8 : derivative ℚ (-12 * X + 183 * X ^ 2 + 2430 * X ^ 3 - 39528 * X ^ 4 + 34992 * X ^ 5 : PowerSeries ℚ) = -12 + 366 * X + 7290 * X ^ 2 - 158112 * X ^ 3 + 174960 * X ^ 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl9 : derivative ℚ (-24 * X - 564 * X ^ 2 + 12096 * X ^ 3 : PowerSeries ℚ) = -24 - 1128 * X + 36288 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl10 : derivative ℚ (-X : PowerSeries ℚ) = -1 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl11 : derivative ℚ (1 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl12 : derivative ℚ (4 * X ^ 2 - 60 * X ^ 3 : PowerSeries ℚ) = 8 * X - 180 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl13 : derivative ℚ (-4 * X + 72 * X ^ 2 - 180 * X ^ 3 : PowerSeries ℚ) = -4 + 144 * X - 540 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl14 : derivative ℚ (-11 * X + 126 * X ^ 2 : PowerSeries ℚ) = -11 + 252 * X := by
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

lemma nz_wu : (1 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_w : (X ^ 1 * (1) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_wu

lemma nz_cu : (-1 + 108 * X ^ 2 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_c : (X ^ 1 * (-1 + 108 * X ^ 2) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_cu

lemma nz_gu : (16 - 488 * X + 4153 * X ^ 2 - 6588 * X ^ 3 + 2916 * X ^ 4 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_g : (X ^ 0 * (16 - 488 * X + 4153 * X ^ 2 - 6588 * X ^ 3 + 2916 * X ^ 4) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_gu

lemma nz_2u : (1 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_2 : (X ^ 0 * (1) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_2u

/-- The derivative of T in the module spanned by the powers of T. -/
lemma hB1 (T G : PowerSeries ℚ) (hT : T ^ 3 + T ^ 2 - 3 * X * T + 2 * X ^ 2 = 0) (hG : X * G = T * (T - X)) : (-X + 108 * X ^ 3) * derivative ℚ T = (-12 * X ^ 2) + (-1 + 12 * X + 72 * X ^ 2) * T + (-1 + 18 * X) * T ^ 2 := by
  have h := congrArg (derivative ℚ) hT
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, dOfNat, Derivation.map_natCast, Derivation.map_one_eq_zero,
    Nat.reduceSub, pow_one] at h
  have hm : (X ^ 1 * (1)) * ((-X + 108 * X ^ 3) * derivative ℚ T - ((-12 * X ^ 2) + (-1 + 12 * X + 72 * X ^ 2) * T + (-1 + 18 * X) * T ^ 2)) = 0 := by
    linear_combination (-2 * T - 2 * T ^ 2 + 3 * X - 21 * X * T - 18 * X * T ^ 2 + 30 * X ^ 2 - 18 * X ^ 2 * T) * h + (-6 + 4 * derivative ℚ T + 6 * T * derivative ℚ T - 54 * X + 45 * X * derivative ℚ T + 54 * X * T * derivative ℚ T + 54 * X ^ 2 * derivative ℚ T) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_w
  linear_combination this

lemma hB2 (T G : PowerSeries ℚ) (hT : T ^ 3 + T ^ 2 - 3 * X * T + 2 * X ^ 2 = 0) (hG : X * G = T * (T - X)) : (-X + 108 * X ^ 3) * derivative ℚ (T ^ 2) = (4 * X ^ 2 - 72 * X ^ 3) + (-6 * X + 84 * X ^ 2) * T + (-12 * X + 144 * X ^ 2) * T ^ 2 := by
  have hd : derivative ℚ (T ^ 2) = 2 * T ^ 1 * derivative ℚ T := by
    rw [Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.reduceSub, pow_one]
    try push_cast
    try ring
  rw [hd]
  have hm : (X ^ 0 * (1)) * ((-X + 108 * X ^ 3) * (2 * T ^ 1 * derivative ℚ T) - ((4 * X ^ 2 - 72 * X ^ 3) + (-6 * X + 84 * X ^ 2) * T + (-12 * X + 144 * X ^ 2) * T ^ 2)) = 0 := by
    linear_combination (2 * T) * hB1 T G hT hG + (-2 + 36 * X) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_2
  linear_combination this

/-- The generating function in the module spanned by the powers of T. -/
lemma e0 (T G : PowerSeries ℚ) (hT : T ^ 3 + T ^ 2 - 3 * X * T + 2 * X ^ 2 = 0) (hG : X * G = T * (T - X)) : ((X) * G) = (0) + (-X) * T + (1) * T ^ 2 := by
  have hm : (X ^ 0 * (1)) * (((X) * G) - ((0) + (-X) * T + (1) * T ^ 2)) = 0 := by
    linear_combination (1) * hG + (0) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_f
  linear_combination this

lemma e1 (T G : PowerSeries ℚ) (hT : T ^ 3 + T ^ 2 - 3 * X * T + 2 * X ^ 2 = 0) (hG : X * G = T * (T - X)) : ((-X + 108 * X ^ 3) * derivative ℚ ((X) * G)) = (4 * X ^ 2 - 60 * X ^ 3) + (-4 * X + 72 * X ^ 2 - 180 * X ^ 3) * T + (-11 * X + 126 * X ^ 2) * T ^ 2 := by
  have h := modk_d T (T ^ 2) ((X) * G) (-X + 108 * X ^ 3) (0) (-X) (1) (0) (-1) (0) (-12 * X ^ 2) (-1 + 12 * X + 72 * X ^ 2) (-1 + 18 * X) (4 * X ^ 2 - 72 * X ^ 3) (-6 * X + 84 * X ^ 2) (-12 * X + 144 * X ^ 2)
    dl4 dl10 dl11 (hB1 T G hT hG) (hB2 T G hT hG) (e0 T G hT hG)
  linear_combination h

lemma e2 (T G : PowerSeries ℚ) (hT : T ^ 3 + T ^ 2 - 3 * X * T + 2 * X ^ 2 = 0) (hG : X * G = T * (T - X)) : ((-X + 108 * X ^ 3) * derivative ℚ ((-X + 108 * X ^ 3) * derivative ℚ ((X) * G))) = (-8 * X ^ 2 + 184 * X ^ 3 + 1296 * X ^ 4 - 26352 * X ^ 5) + (8 * X - 198 * X ^ 2 - 816 * X ^ 3 + 29160 * X ^ 4 - 71280 * X ^ 5) * T + (15 * X - 264 * X ^ 2 - 2808 * X ^ 3 + 42120 * X ^ 4) * T ^ 2 := by
  have h := modk_d T (T ^ 2) ((-X + 108 * X ^ 3) * derivative ℚ ((X) * G)) (-X + 108 * X ^ 3) (4 * X ^ 2 - 60 * X ^ 3) (-4 * X + 72 * X ^ 2 - 180 * X ^ 3) (-11 * X + 126 * X ^ 2) (8 * X - 180 * X ^ 2) (-4 + 144 * X - 540 * X ^ 2) (-11 + 252 * X) (-12 * X ^ 2) (-1 + 12 * X + 72 * X ^ 2) (-1 + 18 * X) (4 * X ^ 2 - 72 * X ^ 3) (-6 * X + 84 * X ^ 2) (-12 * X + 144 * X ^ 2)
    dl12 dl13 dl14 (hB1 T G hT hG) (hB2 T G hT hG) (e1 T G hT hG)
  linear_combination h

/-- The derived differential equation of G. -/
lemma hZ (T G : PowerSeries ℚ) (hT : T ^ 3 + T ^ 2 - 3 * X * T + 2 * X ^ 2 = 0) (hG : X * G = T * (T - X)) : (4 - 150 * X + 1212 * X ^ 2 - 1932 * X ^ 3 + 1296 * X ^ 4) * G + (-4 * X + 918 * X ^ 3 - 6588 * X ^ 4) * derivative ℚ G + (-4 * X ^ 2 + 61 * X ^ 3 + 378 * X ^ 4 - 6588 * X ^ 5 + 5832 * X ^ 6) * derivative ℚ (derivative ℚ G) = -12 * X ^ 2 - 188 * X ^ 3 + 3024 * X ^ 4 := by
  have h : (28 * X - 1050 * X ^ 2 + 5496 * X ^ 3 + 100440 * X ^ 4 - 920160 * X ^ 5 + 1399680 * X ^ 6) * ((X) * G) + (8 - 183 * X - 1080 * X ^ 2 + 26352 * X ^ 3 - 29160 * X ^ 4) * ((-X + 108 * X ^ 3) * derivative ℚ ((X) * G)) + (4 - 61 * X + 54 * X ^ 2) * ((-X + 108 * X ^ 3) * derivative ℚ ((-X + 108 * X ^ 3) * derivative ℚ ((X) * G))) = 12 * X ^ 3 + 188 * X ^ 4 - 4320 * X ^ 5 - 20304 * X ^ 6 + 326592 * X ^ 7 := by
    linear_combination (28 * X - 1050 * X ^ 2 + 5496 * X ^ 3 + 100440 * X ^ 4 - 920160 * X ^ 5 + 1399680 * X ^ 6) * e0 T G hT hG + (8 - 183 * X - 1080 * X ^ 2 + 26352 * X ^ 3 - 29160 * X ^ 4) * e1 T G hT hG + (4 - 61 * X + 54 * X ^ 2) * e2 T G hT hG
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, dOfNat, Derivation.map_natCast, Derivation.map_one_eq_zero,
    Nat.reduceSub, pow_one] at h
  have hm : (X ^ 1 * (-1 + 108 * X ^ 2)) * ((4 - 150 * X + 1212 * X ^ 2 - 1932 * X ^ 3 + 1296 * X ^ 4) * G + (-4 * X + 918 * X ^ 3 - 6588 * X ^ 4) * derivative ℚ G + (-4 * X ^ 2 + 61 * X ^ 3 + 378 * X ^ 4 - 6588 * X ^ 5 + 5832 * X ^ 6) * derivative ℚ (derivative ℚ G) - (-12 * X ^ 2 - 188 * X ^ 3 + 3024 * X ^ 4)) = 0 := by
    linear_combination h
  have := (mul_eq_zero.mp hm).resolve_left nz_c
  linear_combination this

/-- The differential equation in the form of the stated recurrence. -/
lemma hT3 (T G : PowerSeries ℚ) (hT : T ^ 3 + T ^ 2 - 3 * X * T + 2 * X ^ 2 = 0) (hG : X * G = T * (T - X)) : (60 + 1920 * X + 72 * X ^ 2) * G + (-60 * X + 180 * X ^ 2 + 3288 * X ^ 3) * derivative ℚ G + (114 * X ^ 2 - 1080 * X ^ 3 + 39276 * X ^ 4) * derivative ℚ (derivative ℚ G) + (-98 * X ^ 3 + 31644 * X ^ 5) * derivative ℚ (derivative ℚ (derivative ℚ G)) + (-39 * X ^ 4 + 4212 * X ^ 6) * derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))) - (168 * X ^ 2) = 0 := by
  have h0 := hZ T G hT hG
  have hp1 : (4 - 150 * X + 1212 * X ^ 2 - 1932 * X ^ 3 + 1296 * X ^ 4) * G + (-4 * X + 918 * X ^ 3 - 6588 * X ^ 4) * derivative ℚ G + (-4 * X ^ 2 + 61 * X ^ 3 + 378 * X ^ 4 - 6588 * X ^ 5 + 5832 * X ^ 6) * derivative ℚ (derivative ℚ G) + (0) * derivative ℚ (derivative ℚ (derivative ℚ G)) = -12 * X ^ 2 - 188 * X ^ 3 + 3024 * X ^ 4 := by linear_combination h0
  have h1 := ord3_d G (4 - 150 * X + 1212 * X ^ 2 - 1932 * X ^ 3 + 1296 * X ^ 4) (-150 + 2424 * X - 5796 * X ^ 2 + 5184 * X ^ 3) (-4 * X + 918 * X ^ 3 - 6588 * X ^ 4) (-4 + 2754 * X ^ 2 - 26352 * X ^ 3) (-4 * X ^ 2 + 61 * X ^ 3 + 378 * X ^ 4 - 6588 * X ^ 5 + 5832 * X ^ 6) (-8 * X + 183 * X ^ 2 + 1512 * X ^ 3 - 32940 * X ^ 4 + 34992 * X ^ 5) (0) (0) (-12 * X ^ 2 - 188 * X ^ 3 + 3024 * X ^ 4) (-24 * X - 564 * X ^ 2 + 12096 * X ^ 3) dl1 dl2 dl3 dl4 dl5 hp1
  have hp2 : (-150 + 2424 * X - 5796 * X ^ 2 + 5184 * X ^ 3) * G + (-150 * X + 3966 * X ^ 2 - 28284 * X ^ 3 + 1296 * X ^ 4) * derivative ℚ G + (-12 * X + 183 * X ^ 2 + 2430 * X ^ 3 - 39528 * X ^ 4 + 34992 * X ^ 5) * derivative ℚ (derivative ℚ G) + (-4 * X ^ 2 + 61 * X ^ 3 + 378 * X ^ 4 - 6588 * X ^ 5 + 5832 * X ^ 6) * derivative ℚ (derivative ℚ (derivative ℚ G)) = -24 * X - 564 * X ^ 2 + 12096 * X ^ 3 := by linear_combination h1
  have h2 := ord3_d G (-150 + 2424 * X - 5796 * X ^ 2 + 5184 * X ^ 3) (2424 - 11592 * X + 15552 * X ^ 2) (-150 * X + 3966 * X ^ 2 - 28284 * X ^ 3 + 1296 * X ^ 4) (-150 + 7932 * X - 84852 * X ^ 2 + 5184 * X ^ 3) (-12 * X + 183 * X ^ 2 + 2430 * X ^ 3 - 39528 * X ^ 4 + 34992 * X ^ 5) (-12 + 366 * X + 7290 * X ^ 2 - 158112 * X ^ 3 + 174960 * X ^ 4) (-4 * X ^ 2 + 61 * X ^ 3 + 378 * X ^ 4 - 6588 * X ^ 5 + 5832 * X ^ 6) (-8 * X + 183 * X ^ 2 + 1512 * X ^ 3 - 32940 * X ^ 4 + 34992 * X ^ 5) (-24 * X - 564 * X ^ 2 + 12096 * X ^ 3) (-24 - 1128 * X + 36288 * X ^ 2) dl6 dl7 dl8 dl3 dl9 hp2
  have hm : (X ^ 0 * (16 - 488 * X + 4153 * X ^ 2 - 6588 * X ^ 3 + 2916 * X ^ 4)) * ((60 + 1920 * X + 72 * X ^ 2) * G + (-60 * X + 180 * X ^ 2 + 3288 * X ^ 3) * derivative ℚ G + (114 * X ^ 2 - 1080 * X ^ 3 + 39276 * X ^ 4) * derivative ℚ (derivative ℚ G) + (-98 * X ^ 3 + 31644 * X ^ 5) * derivative ℚ (derivative ℚ (derivative ℚ G)) + (-39 * X ^ 4 + 4212 * X ^ 6) * derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))) - (168 * X ^ 2)) = 0 := by
    linear_combination (240 - 5190 * X + 12690 * X ^ 2) * h0 + (-388 * X + 8296 * X ^ 2 - 9450 * X ^ 3) * h1 + (156 * X ^ 2 - 2379 * X ^ 3 + 2106 * X ^ 4) * h2
  exact (mul_eq_zero.mp hm).resolve_left nz_g

lemma hTC (T G : PowerSeries ℚ) (hT : T ^ 3 + T ^ 2 - 3 * X * T + 2 * X ^ 2 = 0) (hG : X * G = T * (T - X)) : C (60 : ℚ) * (X ^ 0 * (G)) + C (1920 : ℚ) * (X ^ 1 * (G)) + C (72 : ℚ) * (X ^ 2 * (G)) + C (-136 : ℚ) * (X ^ 0 * (X * derivative ℚ G)) + C (1260 : ℚ) * (X ^ 1 * (X * derivative ℚ G)) + C (2028 : ℚ) * (X ^ 2 * (X * derivative ℚ G)) + C (-21 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) + C (-1080 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) + C (-9324 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) + C (136 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (6372 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (-39 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) + C (4212 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) - (C (168 : ℚ) * X ^ 2) = 0 := by
  have h := hT3 T G hT hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h + (-21 - 1080 * X - 9324 * X ^ 2) * theta2 G + (136 + 6372 * X ^ 2) * theta3 G + (-39 + 4212 * X ^ 2) * theta4 G

lemma hrec (T G : PowerSeries ℚ) (hT : T ^ 3 + T ^ 2 - 3 * X * T + 2 * X ^ 2 = 0) (hG : X * G = T * (T - X)) (N : ℕ) : ((60) * ((N : ℚ) + 4) ^ 0 + (-136) * ((N : ℚ) + 4) ^ 1 + (-21) * ((N : ℚ) + 4) ^ 2 + (136) * ((N : ℚ) + 4) ^ 3 + (-39) * ((N : ℚ) + 4) ^ 4) * coeff (N + 4) G + ((-420) * ((N : ℚ) + 4) ^ 0 + (3420) * ((N : ℚ) + 4) ^ 1 + (-1080) * ((N : ℚ) + 4) ^ 2) * coeff (N + 3) G + ((-24864) * ((N : ℚ) + 4) ^ 0 + (-18996) * ((N : ℚ) + 4) ^ 1 + (53532) * ((N : ℚ) + 4) ^ 2 + (-27324) * ((N : ℚ) + 4) ^ 3 + (4212) * ((N : ℚ) + 4) ^ 4) * coeff (N + 2) G = 0 := by
  have h := congrArg (coeff (N + 4)) (hTC T G hT hG)
  have e0_0 : coeff (N + 4) (X ^ 0 * (G)) = ((N : ℚ) + 4) ^ 0 * coeff (N + 4) G := by
    rw [show N + 4 = N + 4 + 0 from rfl, coeff_X_pow_mul]
    push_cast
    ring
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
  have e2_3 : coeff (N + 4) (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 2) ^ 3 * coeff (N + 2) G := by
    rw [show N + 4 = N + 2 + 2 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e0_4 : coeff (N + 4) (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) = ((N : ℚ) + 4) ^ 4 * coeff (N + 4) G := by
    rw [show N + 4 = N + 4 + 0 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e2_4 : coeff (N + 4) (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) = ((N : ℚ) + 2) ^ 4 * coeff (N + 2) G := by
    rw [show N + 4 = N + 2 + 2 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have s2 : coeff (N + 4) (X ^ 2 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [map_add, map_sub, coeff_C_mul, e0_0, e1_0, e2_0, e0_1, e1_1, e2_1, e0_2, e1_2, e2_2, e0_3, e2_3, e0_4, e2_4, s2, map_zero, mul_zero, sub_zero, add_zero] at h
  linear_combination h

end OMA.P143020

theorem OMA.solution : type_of% @OMA.S_oeis_a143020.main := by
  intro T G hT _ _ hG n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 4 := ⟨n - 4, by omega⟩
  have h := OMA.P143020.hrec T G hT hG N
  have t1 : N + 4 - 1 = N + 3 := by omega
  have t2 : N + 4 - 2 = N + 2 := by omega
  simp only [t1, t2]
  push_cast
  linear_combination h
