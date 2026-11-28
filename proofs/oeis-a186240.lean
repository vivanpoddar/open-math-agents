import OMAStatements.S_oeis_a186240
import Mathlib

namespace OMA.P186240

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

lemma dl0 : derivative ℚ (-12 * X ^ 2 + 35 * X ^ 3 + 20 * X ^ 4 + 204 * X ^ 5 : PowerSeries ℚ) = -24 * X + 105 * X ^ 2 + 80 * X ^ 3 + 1020 * X ^ 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl1 : derivative ℚ (0 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl2 : derivative ℚ (1 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl3 : derivative ℚ (-18 * X + 16 * X ^ 2 : PowerSeries ℚ) = -18 + 32 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl4 : derivative ℚ (18 * X - 46 * X ^ 2 - 6 * X ^ 3 - 204 * X ^ 4 : PowerSeries ℚ) = 18 - 92 * X - 18 * X ^ 2 - 816 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl5 : derivative ℚ (3 * X ^ 3 + 78 * X ^ 4 : PowerSeries ℚ) = 9 * X ^ 2 + 312 * X ^ 3 := by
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

lemma nz_2u : (1 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_2 : (X ^ 0 * (1) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_2u

lemma nz_cu : (-36 + 105 * X + 60 * X ^ 2 + 612 * X ^ 3 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_c : (X ^ 5 * (-36 + 105 * X + 60 * X ^ 2 + 612 * X ^ 3) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_cu

lemma nz_gu : (1 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_g : (X ^ 0 * (1) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_gu

/-- The derivative of T in the module spanned by 1, T, T^2. -/
lemma hB1 (T G : PowerSeries ℚ) (hT : T = 1 + X * T + X ^ 2 * T ^ 2 + 3 * X ^ 3 * T ^ 3) (hG : G = T) : (-12 * X ^ 2 + 35 * X ^ 3 + 20 * X ^ 4 + 204 * X ^ 5) * derivative ℚ T = (-18 * X + 16 * X ^ 2) + (18 * X - 46 * X ^ 2 - 6 * X ^ 3 - 204 * X ^ 4) * T + (3 * X ^ 3 + 78 * X ^ 4) * T ^ 2 := by
  have h := congrArg (derivative ℚ) hT
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one] at h
  have hm : (X ^ 0 * (1)) * ((-12 * X ^ 2 + 35 * X ^ 3 + 20 * X ^ 4 + 204 * X ^ 5) * derivative ℚ T - ((-18 * X + 16 * X ^ 2) + (18 * X - 46 * X ^ 2 - 6 * X ^ 3 - 204 * X ^ 4) * T + (3 * X ^ 3 + 78 * X ^ 4) * T ^ 2)) = 0 := by
    linear_combination (-12 * X ^ 2 + 23 * X ^ 3 - 2 * X ^ 4 + 21 * X ^ 4 * T + 62 * X ^ 5 * T + 54 * X ^ 5 * T ^ 2 - 48 * X ^ 6 * T ^ 2) * h + (-18 * X + 16 * X ^ 2 - 45 * X ^ 3 * T - 45 * X ^ 4 * derivative ℚ T - 202 * X ^ 4 * T - 162 * X ^ 4 * T ^ 2 - 202 * X ^ 5 * derivative ℚ T - 162 * X ^ 5 * T * derivative ℚ T + 144 * X ^ 5 * T ^ 2 + 144 * X ^ 6 * T * derivative ℚ T) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_w
  linear_combination this

lemma hB2 (T G : PowerSeries ℚ) (hT : T = 1 + X * T + X ^ 2 * T ^ 2 + 3 * X ^ 3 * T ^ 3) (hG : G = T) : (-12 * X ^ 2 + 35 * X ^ 3 + 20 * X ^ 4 + 204 * X ^ 5) * derivative ℚ (T ^ 2) = (-2 - 52 * X) + (2 + 14 * X - 20 * X ^ 2) * T + (36 * X - 94 * X ^ 2 - 64 * X ^ 3 - 408 * X ^ 4) * T ^ 2 := by
  have hd : derivative ℚ (T ^ 2) = 2 * T * derivative ℚ T := by
    rw [pow_two, Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  rw [hd]
  have hm : (X ^ 0 * (1)) * ((-12 * X ^ 2 + 35 * X ^ 3 + 20 * X ^ 4 + 204 * X ^ 5) * (2 * T * derivative ℚ T) - ((-2 - 52 * X) + (2 + 14 * X - 20 * X ^ 2) * T + (36 * X - 94 * X ^ 2 - 64 * X ^ 3 - 408 * X ^ 4) * T ^ 2)) = 0 := by
    linear_combination (2 * T) * hB1 T G hT hG + (-2 - 52 * X) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_2
  linear_combination this

/-- The generating function in the module spanned by 1, T, T^2. -/
lemma e0 (T G : PowerSeries ℚ) (hT : T = 1 + X * T + X ^ 2 * T ^ 2 + 3 * X ^ 3 * T ^ 3) (hG : G = T) : ((1) * G) = (0) + (1) * T + (0) * T ^ 2 := by
  have hm : (X ^ 0 * (1)) * (((1) * G) - ((0) + (1) * T + (0) * T ^ 2)) = 0 := by
    linear_combination (1) * hG + (0) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_f
  linear_combination this

lemma e1 (T G : PowerSeries ℚ) (hT : T = 1 + X * T + X ^ 2 * T ^ 2 + 3 * X ^ 3 * T ^ 3) (hG : G = T) : (-12 * X ^ 2 + 35 * X ^ 3 + 20 * X ^ 4 + 204 * X ^ 5) * derivative ℚ ((1) * G) = (-18 * X + 16 * X ^ 2) + (18 * X - 46 * X ^ 2 - 6 * X ^ 3 - 204 * X ^ 4) * T + (3 * X ^ 3 + 78 * X ^ 4) * T ^ 2 := by
  have h := mod3_d0 T (T ^ 2) ((1) * G) (0) (1) (0) (0) (0) (0)
    dl1 dl2 dl1 (e0 T G hT hG)
  linear_combination (-12 * X ^ 2 + 35 * X ^ 3 + 20 * X ^ 4 + 204 * X ^ 5) * h + (1) * hB1 T G hT hG + (0) * hB2 T G hT hG

lemma e2 (T G : PowerSeries ℚ) (hT : T = 1 + X * T + X ^ 2 * T ^ 2 + 3 * X ^ 3 * T ^ 3) (hG : G = T) : (-12 * X ^ 2 + 35 * X ^ 3 + 20 * X ^ 4 + 204 * X ^ 5) * ((-24 * X + 105 * X ^ 2 + 80 * X ^ 3 + 1020 * X ^ 4) * derivative ℚ ((1) * G) + (-12 * X ^ 2 + 35 * X ^ 3 + 20 * X ^ 4 + 204 * X ^ 5) * derivative ℚ (derivative ℚ ((1) * G)))
    = (-108 * X ^ 2 + 96 * X ^ 3 - 180 * X ^ 4 - 3512 * X ^ 5 + 3264 * X ^ 6) + (108 * X ^ 2 + 84 * X ^ 3 - 546 * X ^ 4 + 5234 * X ^ 5 - 30444 * X ^ 6 - 17544 * X ^ 7 - 124848 * X ^ 8) * T + (54 * X ^ 4 + 363 * X ^ 5 - 30 * X ^ 6 + 780 * X ^ 7 + 15912 * X ^ 8) * T ^ 2 := by
  have h := mod3_d T (T ^ 2) ((1) * G) (-12 * X ^ 2 + 35 * X ^ 3 + 20 * X ^ 4 + 204 * X ^ 5) (-24 * X + 105 * X ^ 2 + 80 * X ^ 3 + 1020 * X ^ 4) (-18 * X + 16 * X ^ 2) (18 * X - 46 * X ^ 2 - 6 * X ^ 3 - 204 * X ^ 4) (3 * X ^ 3 + 78 * X ^ 4) (-2 - 52 * X) (2 + 14 * X - 20 * X ^ 2) (36 * X - 94 * X ^ 2 - 64 * X ^ 3 - 408 * X ^ 4)
    (-18 * X + 16 * X ^ 2) (18 * X - 46 * X ^ 2 - 6 * X ^ 3 - 204 * X ^ 4) (3 * X ^ 3 + 78 * X ^ 4) (-18 + 32 * X) (18 - 92 * X - 18 * X ^ 2 - 816 * X ^ 3) (9 * X ^ 2 + 312 * X ^ 3) dl0 dl3 dl4 dl5
    (hB1 T G hT hG) (hB2 T G hT hG) (e1 T G hT hG)
  linear_combination h

/-- The second-order equation of H. -/
lemma ode2 (T G : PowerSeries ℚ) (hT : T = 1 + X * T + X ^ 2 * T ^ 2 + 3 * X ^ 3 * T ^ 3) (hG : G = T) : (-12 * X ^ 2 - 277 * X ^ 3 + 930 * X ^ 4 + 724 * X ^ 5 + 5304 * X ^ 6) * derivative ℚ (derivative ℚ ((1) * G)) + (-42 * X - 640 * X ^ 2 + 2820 * X ^ 3 + 2840 * X ^ 4 + 21216 * X ^ 5) * derivative ℚ ((1) * G)
    + (-18 + 76 * X + 816 * X ^ 2 + 1392 * X ^ 3 + 10608 * X ^ 4) * ((1) * G) = -18 + 16 * X := by
  have hm : (X ^ 5 * (-36 + 105 * X + 60 * X ^ 2 + 612 * X ^ 3)) * ((-12 * X ^ 2 - 277 * X ^ 3 + 930 * X ^ 4 + 724 * X ^ 5 + 5304 * X ^ 6) * derivative ℚ (derivative ℚ ((1) * G)) + (-42 * X - 640 * X ^ 2 + 2820 * X ^ 3 + 2840 * X ^ 4 + 21216 * X ^ 5) * derivative ℚ ((1) * G)
      + (-18 + 76 * X + 816 * X ^ 2 + 1392 * X ^ 3 + 10608 * X ^ 4) * ((1) * G) - (-18 + 16 * X)) = 0 := by
    linear_combination (648 * X ^ 5 - 4626 * X ^ 6 - 22476 * X ^ 7 + 29112 * X ^ 8 - 140256 * X ^ 9 + 1696752 * X ^ 10 + 1488384 * X ^ 11 + 6492096 * X ^ 12) * e0 T G hT hG + (-54 * X ^ 4 - 363 * X ^ 5 + 30 * X ^ 6 - 780 * X ^ 7 - 15912 * X ^ 8) * e1 T G hT hG + (3 * X ^ 3 + 78 * X ^ 4) * e2 T G hT hG
  have := (mul_eq_zero.mp hm).resolve_left nz_c
  linear_combination this

lemma dH_eq (G : PowerSeries ℚ) : derivative ℚ ((1) * G)
    = (0) * G + (1) * derivative ℚ G := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma ddH_eq (G : PowerSeries ℚ) : derivative ℚ (derivative ℚ ((1) * G))
    = (0) * G + (0) * derivative ℚ G + (1) * derivative ℚ (derivative ℚ G) := by
  rw [dH_eq]
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

/-- The derived differential equation of G. -/
lemma hZ (T G : PowerSeries ℚ) (hT : T = 1 + X * T + X ^ 2 * T ^ 2 + 3 * X ^ 3 * T ^ 3) (hG : G = T) : (-18 + 76 * X + 816 * X ^ 2 + 1392 * X ^ 3 + 10608 * X ^ 4) * G + (-42 * X - 640 * X ^ 2 + 2820 * X ^ 3 + 2840 * X ^ 4 + 21216 * X ^ 5) * derivative ℚ G + (-12 * X ^ 2 - 277 * X ^ 3 + 930 * X ^ 4 + 724 * X ^ 5 + 5304 * X ^ 6) * derivative ℚ (derivative ℚ G) = -18 + 16 * X := by
  have h := ode2 T G hT hG
  rw [ddH_eq, dH_eq] at h
  linear_combination h

/-- The differential equation in the form of the stated recurrence. -/
lemma hT3 (T G : PowerSeries ℚ) (hT : T = 1 + X * T + X ^ 2 * T ^ 2 + 3 * X ^ 3 * T ^ 3) (hG : G = T) : (18 - 76 * X - 816 * X ^ 2 - 1392 * X ^ 3 - 10608 * X ^ 4) * G + (42 * X + 640 * X ^ 2 - 2820 * X ^ 3 - 2840 * X ^ 4 - 21216 * X ^ 5) * derivative ℚ G + (12 * X ^ 2 + 277 * X ^ 3 - 930 * X ^ 4 - 724 * X ^ 5 - 5304 * X ^ 6) * derivative ℚ (derivative ℚ G) - (18 - 16 * X) = 0 := by
  have h0 := hZ T G hT hG
  have hm : (X ^ 0 * (1)) * ((18 - 76 * X - 816 * X ^ 2 - 1392 * X ^ 3 - 10608 * X ^ 4) * G + (42 * X + 640 * X ^ 2 - 2820 * X ^ 3 - 2840 * X ^ 4 - 21216 * X ^ 5) * derivative ℚ G + (12 * X ^ 2 + 277 * X ^ 3 - 930 * X ^ 4 - 724 * X ^ 5 - 5304 * X ^ 6) * derivative ℚ (derivative ℚ G) - (18 - 16 * X)) = 0 := by
    linear_combination (-1) * h0
  exact (mul_eq_zero.mp hm).resolve_left nz_g

lemma hTC (T G : PowerSeries ℚ) (hT : T = 1 + X * T + X ^ 2 * T ^ 2 + 3 * X ^ 3 * T ^ 3) (hG : G = T) : C (18 : ℚ) * (X ^ 0 * (G)) + C (-76 : ℚ) * (X ^ 1 * (G)) + C (-816 : ℚ) * (X ^ 2 * (G)) + C (-1392 : ℚ) * (X ^ 3 * (G)) + C (-10608 : ℚ) * (X ^ 4 * (G)) + C (30 : ℚ) * (X ^ 0 * (X * derivative ℚ G)) + C (363 : ℚ) * (X ^ 1 * (X * derivative ℚ G)) + C (-1890 : ℚ) * (X ^ 2 * (X * derivative ℚ G)) + C (-2116 : ℚ) * (X ^ 3 * (X * derivative ℚ G)) + C (-15912 : ℚ) * (X ^ 4 * (X * derivative ℚ G)) + C (12 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) + C (277 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) + C (-930 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) + C (-724 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ G))) + C (-5304 : ℚ) * (X ^ 4 * (X * derivative ℚ (X * derivative ℚ G))) - (C (18 : ℚ) * X ^ 0 + C (-16 : ℚ) * X ^ 1) = 0 := by
  have h := hT3 T G hT hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h + (12 + 277 * X - 930 * X ^ 2 - 724 * X ^ 3 - 5304 * X ^ 4) * theta2 G

lemma hrec (T G : PowerSeries ℚ) (hT : T = 1 + X * T + X ^ 2 * T ^ 2 + 3 * X ^ 3 * T ^ 3) (hG : G = T) (N : ℕ) : ((18) * ((N : ℚ) + 4) ^ 0 + (30) * ((N : ℚ) + 4) ^ 1 + (12) * ((N : ℚ) + 4) ^ 2) * coeff (N + 4) G + ((-162) * ((N : ℚ) + 4) ^ 0 + (-191) * ((N : ℚ) + 4) ^ 1 + (277) * ((N : ℚ) + 4) ^ 2) * coeff (N + 3) G + ((-756) * ((N : ℚ) + 4) ^ 0 + (1830) * ((N : ℚ) + 4) ^ 1 + (-930) * ((N : ℚ) + 4) ^ 2) * coeff (N + 2) G + ((-1560) * ((N : ℚ) + 4) ^ 0 + (2228) * ((N : ℚ) + 4) ^ 1 + (-724) * ((N : ℚ) + 4) ^ 2) * coeff (N + 1) G + ((-31824) * ((N : ℚ) + 4) ^ 0 + (26520) * ((N : ℚ) + 4) ^ 1 + (-5304) * ((N : ℚ) + 4) ^ 2) * coeff (N + 0) G = 0 := by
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
  have e3_0 : coeff (N + 4) (X ^ 3 * (G)) = ((N : ℚ) + 1) ^ 0 * coeff (N + 1) G := by
    rw [show N + 4 = N + 1 + 3 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e4_0 : coeff (N + 4) (X ^ 4 * (G)) = ((N : ℚ) + 0) ^ 0 * coeff (N + 0) G := by
    rw [show N + 4 = N + 0 + 4 from rfl, coeff_X_pow_mul]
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
  have s0 : coeff (N + 4) (X ^ 0 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s1 : coeff (N + 4) (X ^ 1 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [map_add, map_sub, coeff_C_mul, e0_0, e1_0, e2_0, e3_0, e4_0, e0_1, e1_1, e2_1, e3_1, e4_1, e0_2, e1_2, e2_2, e3_2, e4_2, s0, s1, map_zero, mul_zero, sub_zero, add_zero] at h
  linear_combination h

end OMA.P186240

theorem OMA.solution : type_of% @OMA.S_oeis_a186240.main := by
  intro G hT n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 4 := ⟨n - 4, by omega⟩
  have h := OMA.P186240.hrec G G hT rfl N
  have t1 : N + 4 - 1 = N + 3 := by omega
  have t2 : N + 4 - 2 = N + 2 := by omega
  have t3 : N + 4 - 3 = N + 1 := by omega
  have t4 : N + 4 - 4 = N + 0 := by omega
  simp only [t1, t2, t3, t4]
  push_cast
  linear_combination h
