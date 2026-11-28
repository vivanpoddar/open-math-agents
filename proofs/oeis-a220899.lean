import OMAStatements.S_oeis_a220899
import Mathlib

namespace OMA.P220899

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

lemma dl0 : derivative ℚ (-4 * X + 19 * X ^ 2 + 23 * X ^ 3 : PowerSeries ℚ) = -4 + 38 * X + 69 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl1 : derivative ℚ (0 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl2 : derivative ℚ (3 - 3 * X : PowerSeries ℚ) = -3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl3 : derivative ℚ (-1 + X : PowerSeries ℚ) = 1 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl4 : derivative ℚ (4 - 15 * X - 34 * X ^ 2 - 69 * X ^ 3 : PowerSeries ℚ) = -15 - 68 * X - 207 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl5 : derivative ℚ (-4 + 23 * X - 4 * X ^ 2 + 23 * X ^ 3 : PowerSeries ℚ) = 23 - 8 * X + 69 * X ^ 2 := by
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

lemma nz_w : (X ^ 0 * (1) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_wu

lemma nz_cu : (32 - 368 * X + 1058 * X ^ 2 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_c : (X ^ 0 * (32 - 368 * X + 1058 * X ^ 2) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_cu

lemma nz_gu : (1 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_g : (X ^ 0 * (1) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_gu

lemma nz_2u : (1 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_2 : (X ^ 0 * (1) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_2u

/-- The derivative of T in the module spanned by the powers of T. -/
lemma hB1 (T G : PowerSeries ℚ) (hT : (1 + X) * T = (1 + X) + X * T ^ 3) (hG : G = (1 - X) * (T * (3 - T))) : (-4 * X + 19 * X ^ 2 + 23 * X ^ 3) * derivative ℚ T = (-2 - 2 * X) + (2 - 7 * X) * T + (3 * X) * T ^ 2 := by
  have h := congrArg (derivative ℚ) hT
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one] at h
  have hm : (X ^ 0 * (1)) * ((-4 * X + 19 * X ^ 2 + 23 * X ^ 3) * derivative ℚ T - ((-2 - 2 * X) + (2 - 7 * X) * T + (3 * X) * T ^ 2)) = 0 := by
    linear_combination (-4 * X - 4 * X ^ 2 + 9 * X ^ 2 * T + 6 * X ^ 2 * T ^ 2) * h + (-2 + 4 * X - 9 * X * T - 6 * X * T ^ 2 - 27 * X ^ 2 * derivative ℚ T - 18 * X ^ 2 * T * derivative ℚ T) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_w
  linear_combination this

lemma hB2 (T G : PowerSeries ℚ) (hT : (1 + X) * T = (1 + X) + X * T ^ 3) (hG : G = (1 - X) * (T * (3 - T))) : (-4 * X + 19 * X ^ 2 + 23 * X ^ 3) * derivative ℚ (T ^ 2) = (-6 - 6 * X) + (2 + 2 * X) * T + (4 - 14 * X) * T ^ 2 := by
  have hd : derivative ℚ (T ^ 2) = 2 * T ^ 1 * derivative ℚ T := by
    rw [Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.reduceSub, pow_one]
    try push_cast
    try ring
  rw [hd]
  have hm : (X ^ 0 * (1)) * ((-4 * X + 19 * X ^ 2 + 23 * X ^ 3) * (2 * T ^ 1 * derivative ℚ T) - ((-6 - 6 * X) + (2 + 2 * X) * T + (4 - 14 * X) * T ^ 2)) = 0 := by
    linear_combination (2 * T) * hB1 T G hT hG + (-6) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_2
  linear_combination this

/-- The generating function in the module spanned by the powers of T. -/
lemma e0 (T G : PowerSeries ℚ) (hT : (1 + X) * T = (1 + X) + X * T ^ 3) (hG : G = (1 - X) * (T * (3 - T))) : ((1) * G) = (0) + (3 - 3 * X) * T + (-1 + X) * T ^ 2 := by
  have hm : (X ^ 0 * (1)) * (((1) * G) - ((0) + (3 - 3 * X) * T + (-1 + X) * T ^ 2)) = 0 := by
    linear_combination (1) * hG + (0) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_f
  linear_combination this

lemma e1 (T G : PowerSeries ℚ) (hT : (1 + X) * T = (1 + X) + X * T ^ 3) (hG : G = (1 - X) * (T * (3 - T))) : ((-4 * X + 19 * X ^ 2 + 23 * X ^ 3) * derivative ℚ ((1) * G)) = (0) + (4 - 15 * X - 34 * X ^ 2 - 69 * X ^ 3) * T + (-4 + 23 * X - 4 * X ^ 2 + 23 * X ^ 3) * T ^ 2 := by
  have h := modk_d T (T ^ 2) ((1) * G) (-4 * X + 19 * X ^ 2 + 23 * X ^ 3) (0) (3 - 3 * X) (-1 + X) (0) (-3) (1) (-2 - 2 * X) (2 - 7 * X) (3 * X) (-6 - 6 * X) (2 + 2 * X) (4 - 14 * X)
    dl1 dl2 dl3 (hB1 T G hT hG) (hB2 T G hT hG) (e0 T G hT hG)
  linear_combination h

lemma e2 (T G : PowerSeries ℚ) (hT : (1 + X) * T = (1 + X) + X * T ^ 3) (hG : G = (1 - X) * (T * (3 - T))) : ((-4 * X + 19 * X ^ 2 + 23 * X ^ 3) * derivative ℚ ((-4 * X + 19 * X ^ 2 + 23 * X ^ 3) * derivative ℚ ((1) * G))) = (16 - 92 * X - 16 * X ^ 2 + 92 * X ^ 3) + (40 * X + 62 * X ^ 2 - 671 * X ^ 3 - 4968 * X ^ 4 - 4761 * X ^ 5) * T + (-16 + 68 * X + 86 * X ^ 2 + 147 * X ^ 3 + 598 * X ^ 4 + 1587 * X ^ 5) * T ^ 2 := by
  have h := modk_d T (T ^ 2) ((-4 * X + 19 * X ^ 2 + 23 * X ^ 3) * derivative ℚ ((1) * G)) (-4 * X + 19 * X ^ 2 + 23 * X ^ 3) (0) (4 - 15 * X - 34 * X ^ 2 - 69 * X ^ 3) (-4 + 23 * X - 4 * X ^ 2 + 23 * X ^ 3) (0) (-15 - 68 * X - 207 * X ^ 2) (23 - 8 * X + 69 * X ^ 2) (-2 - 2 * X) (2 - 7 * X) (3 * X) (-6 - 6 * X) (2 + 2 * X) (4 - 14 * X)
    dl1 dl4 dl5 (hB1 T G hT hG) (hB2 T G hT hG) (e1 T G hT hG)
  linear_combination h

/-- The derived differential equation of G. -/
lemma hZ (T G : PowerSeries ℚ) (hT : (1 + X) * T = (1 + X) + X * T ^ 3) (hG : G = (1 - X) * (T * (3 - T))) : (-2 - 2 * X + 18 * X ^ 2 + 90 * X ^ 3 + 48 * X ^ 4) * G + (-10 * X + 38 * X ^ 2 + 58 * X ^ 3 - 38 * X ^ 4 - 48 * X ^ 5) * derivative ℚ G + (-4 * X ^ 2 + 23 * X ^ 3 + 8 * X ^ 4 - 46 * X ^ 5 - 4 * X ^ 6 + 23 * X ^ 7) * derivative ℚ (derivative ℚ G) = -4 + 8 * X - 8 * X ^ 3 + 4 * X ^ 4 := by
  have h : (-64 + 672 * X - 804 * X ^ 2 - 5860 * X ^ 3 - 12540 * X ^ 4 + 77556 * X ^ 5 + 50784 * X ^ 6) * ((1) * G) + (48 - 292 * X - 76 * X ^ 2 + 550 * X ^ 3 + 2944 * X ^ 4 - 3174 * X ^ 5) * ((-4 * X + 19 * X ^ 2 + 23 * X ^ 3) * derivative ℚ ((1) * G)) + (-8 + 62 * X - 100 * X ^ 2 + 46 * X ^ 3) * ((-4 * X + 19 * X ^ 2 + 23 * X ^ 3) * derivative ℚ ((-4 * X + 19 * X ^ 2 + 23 * X ^ 3) * derivative ℚ ((1) * G))) = -128 + 1728 * X - 7176 * X ^ 2 + 8208 * X ^ 3 + 3072 * X ^ 4 - 9936 * X ^ 5 + 4232 * X ^ 6 := by
    linear_combination (-64 + 672 * X - 804 * X ^ 2 - 5860 * X ^ 3 - 12540 * X ^ 4 + 77556 * X ^ 5 + 50784 * X ^ 6) * e0 T G hT hG + (48 - 292 * X - 76 * X ^ 2 + 550 * X ^ 3 + 2944 * X ^ 4 - 3174 * X ^ 5) * e1 T G hT hG + (-8 + 62 * X - 100 * X ^ 2 + 46 * X ^ 3) * e2 T G hT hG
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one] at h
  have hm : (X ^ 0 * (32 - 368 * X + 1058 * X ^ 2)) * ((-2 - 2 * X + 18 * X ^ 2 + 90 * X ^ 3 + 48 * X ^ 4) * G + (-10 * X + 38 * X ^ 2 + 58 * X ^ 3 - 38 * X ^ 4 - 48 * X ^ 5) * derivative ℚ G + (-4 * X ^ 2 + 23 * X ^ 3 + 8 * X ^ 4 - 46 * X ^ 5 - 4 * X ^ 6 + 23 * X ^ 7) * derivative ℚ (derivative ℚ G) - (-4 + 8 * X - 8 * X ^ 3 + 4 * X ^ 4)) = 0 := by
    linear_combination h
  have := (mul_eq_zero.mp hm).resolve_left nz_c
  linear_combination this

/-- The differential equation in the form of the stated recurrence. -/
lemma hT3 (T G : PowerSeries ℚ) (hT : (1 + X) * T = (1 + X) + X * T ^ 3) (hG : G = (1 - X) * (T * (3 - T))) : (2 + 2 * X - 18 * X ^ 2 - 90 * X ^ 3 - 48 * X ^ 4) * G + (10 * X - 38 * X ^ 2 - 58 * X ^ 3 + 38 * X ^ 4 + 48 * X ^ 5) * derivative ℚ G + (4 * X ^ 2 - 23 * X ^ 3 - 8 * X ^ 4 + 46 * X ^ 5 + 4 * X ^ 6 - 23 * X ^ 7) * derivative ℚ (derivative ℚ G) - (4 - 8 * X + 8 * X ^ 3 - 4 * X ^ 4) = 0 := by
  have h0 := hZ T G hT hG
  have hm : (X ^ 0 * (1)) * ((2 + 2 * X - 18 * X ^ 2 - 90 * X ^ 3 - 48 * X ^ 4) * G + (10 * X - 38 * X ^ 2 - 58 * X ^ 3 + 38 * X ^ 4 + 48 * X ^ 5) * derivative ℚ G + (4 * X ^ 2 - 23 * X ^ 3 - 8 * X ^ 4 + 46 * X ^ 5 + 4 * X ^ 6 - 23 * X ^ 7) * derivative ℚ (derivative ℚ G) - (4 - 8 * X + 8 * X ^ 3 - 4 * X ^ 4)) = 0 := by
    linear_combination (-1) * h0
  exact (mul_eq_zero.mp hm).resolve_left nz_g

lemma hTC (T G : PowerSeries ℚ) (hT : (1 + X) * T = (1 + X) + X * T ^ 3) (hG : G = (1 - X) * (T * (3 - T))) : C (2 : ℚ) * (X ^ 0 * (G)) + C (2 : ℚ) * (X ^ 1 * (G)) + C (-18 : ℚ) * (X ^ 2 * (G)) + C (-90 : ℚ) * (X ^ 3 * (G)) + C (-48 : ℚ) * (X ^ 4 * (G)) + C (6 : ℚ) * (X ^ 0 * (X * derivative ℚ G)) + C (-15 : ℚ) * (X ^ 1 * (X * derivative ℚ G)) + C (-50 : ℚ) * (X ^ 2 * (X * derivative ℚ G)) + C (-8 : ℚ) * (X ^ 3 * (X * derivative ℚ G)) + C (44 : ℚ) * (X ^ 4 * (X * derivative ℚ G)) + C (23 : ℚ) * (X ^ 5 * (X * derivative ℚ G)) + C (4 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) + C (-23 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) + C (-8 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) + C (46 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ G))) + C (4 : ℚ) * (X ^ 4 * (X * derivative ℚ (X * derivative ℚ G))) + C (-23 : ℚ) * (X ^ 5 * (X * derivative ℚ (X * derivative ℚ G))) - (C (4 : ℚ) * X ^ 0 + C (-8 : ℚ) * X ^ 1 + C (8 : ℚ) * X ^ 3 + C (-4 : ℚ) * X ^ 4) = 0 := by
  have h := hT3 T G hT hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h + (4 - 23 * X - 8 * X ^ 2 + 46 * X ^ 3 + 4 * X ^ 4 - 23 * X ^ 5) * theta2 G

lemma hrec (T G : PowerSeries ℚ) (hT : (1 + X) * T = (1 + X) + X * T ^ 3) (hG : G = (1 - X) * (T * (3 - T))) (N : ℕ) : ((2) * ((N : ℚ) + 7) ^ 0 + (6) * ((N : ℚ) + 7) ^ 1 + (4) * ((N : ℚ) + 7) ^ 2) * coeff (N + 7) G + ((-6) * ((N : ℚ) + 7) ^ 0 + (31) * ((N : ℚ) + 7) ^ 1 + (-23) * ((N : ℚ) + 7) ^ 2) * coeff (N + 6) G + ((50) * ((N : ℚ) + 7) ^ 0 + (-18) * ((N : ℚ) + 7) ^ 1 + (-8) * ((N : ℚ) + 7) ^ 2) * coeff (N + 5) G + ((348) * ((N : ℚ) + 7) ^ 0 + (-284) * ((N : ℚ) + 7) ^ 1 + (46) * ((N : ℚ) + 7) ^ 2) * coeff (N + 4) G + ((-160) * ((N : ℚ) + 7) ^ 0 + (12) * ((N : ℚ) + 7) ^ 1 + (4) * ((N : ℚ) + 7) ^ 2) * coeff (N + 3) G + ((-690) * ((N : ℚ) + 7) ^ 0 + (253) * ((N : ℚ) + 7) ^ 1 + (-23) * ((N : ℚ) + 7) ^ 2) * coeff (N + 2) G = 0 := by
  have h := congrArg (coeff (N + 7)) (hTC T G hT hG)
  have e0_0 : coeff (N + 7) (X ^ 0 * (G)) = ((N : ℚ) + 7) ^ 0 * coeff (N + 7) G := by
    rw [show N + 7 = N + 7 + 0 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e1_0 : coeff (N + 7) (X ^ 1 * (G)) = ((N : ℚ) + 6) ^ 0 * coeff (N + 6) G := by
    rw [show N + 7 = N + 6 + 1 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e2_0 : coeff (N + 7) (X ^ 2 * (G)) = ((N : ℚ) + 5) ^ 0 * coeff (N + 5) G := by
    rw [show N + 7 = N + 5 + 2 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e3_0 : coeff (N + 7) (X ^ 3 * (G)) = ((N : ℚ) + 4) ^ 0 * coeff (N + 4) G := by
    rw [show N + 7 = N + 4 + 3 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e4_0 : coeff (N + 7) (X ^ 4 * (G)) = ((N : ℚ) + 3) ^ 0 * coeff (N + 3) G := by
    rw [show N + 7 = N + 3 + 4 from rfl, coeff_X_pow_mul]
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
  have s0 : coeff (N + 7) (X ^ 0 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s1 : coeff (N + 7) (X ^ 1 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s3 : coeff (N + 7) (X ^ 3 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s4 : coeff (N + 7) (X ^ 4 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [map_add, map_sub, coeff_C_mul, e0_0, e1_0, e2_0, e3_0, e4_0, e0_1, e1_1, e2_1, e3_1, e4_1, e5_1, e0_2, e1_2, e2_2, e3_2, e4_2, e5_2, s0, s1, s3, s4, map_zero, mul_zero, sub_zero, add_zero] at h
  linear_combination h

end OMA.P220899

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a220899.main := by
  intro Y T P G hY hT hP hG n hn
  have hY0 : constantCoeff Y = 0 := by
    have h := congrArg constantCoeff hY
    simpa using h
  have hs : HasSubst Y := HasSubst.of_constantCoeff_zero' hY0
  have e : ∀ f : PowerSeries ℚ, subst Y f = substAlgHom hs f := fun f =>
    (congrFun (coe_substAlgHom hs) f).symm
  have hT' : substAlgHom hs T = 1 + Y * (substAlgHom hs T) ^ 3 := by
    have h := congrArg (substAlgHom hs) hT
    rw [map_add, map_one, map_mul, map_pow, substAlgHom_X] at h
    exact h
  have hP' : P = substAlgHom hs T * (3 - substAlgHom hs T) := by
    rw [hP, e, map_mul, map_sub, map_ofNat]
  have hT2 : (1 + X) * substAlgHom hs T = (1 + X) + X * (substAlgHom hs T) ^ 3 := by
    linear_combination (1 + X) * hT' + (substAlgHom hs T) ^ 3 * hY
  have hG2 : G = (1 - X) * (substAlgHom hs T * (3 - substAlgHom hs T)) := by
    rw [hG, hP']
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 7 := ⟨n - 7, by omega⟩
  have h := OMA.P220899.hrec (substAlgHom hs T) G hT2 hG2 N
  have t1 : N + 7 - 1 = N + 6 := by omega
  have t2 : N + 7 - 2 = N + 5 := by omega
  have t3 : N + 7 - 3 = N + 4 := by omega
  have t4 : N + 7 - 4 = N + 3 := by omega
  have t5 : N + 7 - 5 = N + 2 := by omega
  simp only [t1, t2, t3, t4, t5]
  push_cast
  linear_combination h
