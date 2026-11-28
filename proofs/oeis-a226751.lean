import OMAStatements.S_oeis_a226751
import Mathlib

namespace OMA.P226751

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

lemma dl0 : derivative ℚ (-4 * X + 27 * X ^ 2 : PowerSeries ℚ) = -4 + 54 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl1 : derivative ℚ (-36 + 78 * X : PowerSeries ℚ) = 78 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl2 : derivative ℚ (55 * X : PowerSeries ℚ) = 55 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl3 : derivative ℚ (42 * X - 36 * X ^ 2 : PowerSeries ℚ) = 42 - 72 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl4 : derivative ℚ (-674 * X + 2322 * X ^ 2 : PowerSeries ℚ) = -674 + 4644 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl5 : derivative ℚ (-26 * X + 918 * X ^ 2 : PowerSeries ℚ) = -26 + 1836 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl6 : derivative ℚ (687 * X ^ 2 - 1296 * X ^ 3 : PowerSeries ℚ) = 1374 * X - 3888 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl7 : derivative ℚ (-36 + 211 * X + 216 * X ^ 2 : PowerSeries ℚ) = 211 + 432 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl8 : derivative ℚ (211 + 432 * X : PowerSeries ℚ) = 432 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl9 : derivative ℚ (-40352 - 57744 * X + 4845174 * X ^ 2 - 7876440 * X ^ 3 - 66064896 * X ^ 4 : PowerSeries ℚ) = -57744 + 9690348 * X - 23629320 * X ^ 2 - 264259584 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl10 : derivative ℚ (26208 - 1080880 * X + 8278950 * X ^ 2 - 1157490 * X ^ 3 - 58349160 * X ^ 4 - 222969024 * X ^ 5 : PowerSeries ℚ) = -1080880 + 16557900 * X - 3472470 * X ^ 2 - 233396640 * X ^ 3 - 1114845120 * X ^ 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl11 : derivative ℚ (52416 * X - 742960 * X ^ 2 + 957380 * X ^ 3 + 22515975 * X ^ 4 - 64910160 * X ^ 5 - 74323008 * X ^ 6 : PowerSeries ℚ) = 52416 - 1485920 * X + 2872140 * X ^ 2 + 90063900 * X ^ 3 - 324550800 * X ^ 4 - 445938048 * X ^ 5 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl12 : derivative ℚ (0 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl13 : derivative ℚ (-14144 + 236256 * X - 1256148 * X ^ 2 + 2064528 * X ^ 3 : PowerSeries ℚ) = 236256 - 2512296 * X + 6193584 * X ^ 2 := by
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

lemma nz_cu : (-12 + 81 * X : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_c : (X ^ 3 * (-12 + 81 * X) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_cu

lemma nz_gu : (-5824 + 87728 * X - 184356 * X ^ 2 - 2337903 * X ^ 3 + 9290376 * X ^ 4 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_g : (X ^ 0 * (-5824 + 87728 * X - 184356 * X ^ 2 - 2337903 * X ^ 3 + 9290376 * X ^ 4) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_gu

/-- The derivative of T in the module spanned by 1, T, T^2. -/
lemma hB1 (T G : PowerSeries ℚ) (hT : T = 1 + X * T ^ 3) (hG : G * (1 + 6 * X * T - 7 * X * T ^ 2) = 1) : (-4 * X + 27 * X ^ 2) * derivative ℚ T = (-2) + (2 - 9 * X) * T + (3 * X) * T ^ 2 := by
  have h := congrArg (derivative ℚ) hT
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one] at h
  have hm : (X ^ 0 * (1)) * ((-4 * X + 27 * X ^ 2) * derivative ℚ T - ((-2) + (2 - 9 * X) * T + (3 * X) * T ^ 2)) = 0 := by
    linear_combination (-4 * X + 9 * X ^ 2 * T + 6 * X ^ 2 * T ^ 2) * h + (-2 - 9 * X * T - 6 * X * T ^ 2 - 27 * X ^ 2 * derivative ℚ T - 18 * X ^ 2 * T * derivative ℚ T) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_w
  linear_combination this

lemma hB2 (T G : PowerSeries ℚ) (hT : T = 1 + X * T ^ 3) (hG : G * (1 + 6 * X * T - 7 * X * T ^ 2) = 1) : (-4 * X + 27 * X ^ 2) * derivative ℚ (T ^ 2) = (-6) + (2) * T + (4 - 18 * X) * T ^ 2 := by
  have hd : derivative ℚ (T ^ 2) = 2 * T * derivative ℚ T := by
    rw [pow_two, Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  rw [hd]
  have hm : (X ^ 0 * (1)) * ((-4 * X + 27 * X ^ 2) * (2 * T * derivative ℚ T) - ((-6) + (2) * T + (4 - 18 * X) * T ^ 2)) = 0 := by
    linear_combination (2 * T) * hB1 T G hT hG + (-6) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_2
  linear_combination this

/-- The generating function in the module spanned by 1, T, T^2. -/
lemma e0 (T G : PowerSeries ℚ) (hT : T = 1 + X * T ^ 3) (hG : G * (1 + 6 * X * T - 7 * X * T ^ 2) = 1) : ((-36 + 211 * X + 216 * X ^ 2) * G) = (-36 + 78 * X) + (55 * X) * T + (42 * X - 36 * X ^ 2) * T ^ 2 := by
  have hm : (X ^ 0 * (1)) * (((-36 + 211 * X + 216 * X ^ 2) * G) - ((-36 + 78 * X) + (55 * X) * T + (42 * X - 36 * X ^ 2) * T ^ 2)) = 0 := by
    linear_combination (-36 + 78 * X + 55 * X * T + 42 * X * T ^ 2 - 36 * X ^ 2 * T ^ 2) * hG + (-133 * X * G - 294 * X * T * G - 216 * X ^ 2 * G + 252 * X ^ 2 * T * G) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_f
  linear_combination this

lemma e1 (T G : PowerSeries ℚ) (hT : T = 1 + X * T ^ 3) (hG : G * (1 + 6 * X * T - 7 * X * T ^ 2) = 1) : (-4 * X + 27 * X ^ 2) * derivative ℚ ((-36 + 211 * X + 216 * X ^ 2) * G) = (-674 * X + 2322 * X ^ 2) + (-26 * X + 918 * X ^ 2) * T + (687 * X ^ 2 - 1296 * X ^ 3) * T ^ 2 := by
  have h := mod3_d0 T (T ^ 2) ((-36 + 211 * X + 216 * X ^ 2) * G) (-36 + 78 * X) (55 * X) (42 * X - 36 * X ^ 2) (78) (55) (42 - 72 * X)
    dl1 dl2 dl3 (e0 T G hT hG)
  linear_combination (-4 * X + 27 * X ^ 2) * h + (55 * X) * hB1 T G hT hG + (42 * X - 36 * X ^ 2) * hB2 T G hT hG

lemma e2 (T G : PowerSeries ℚ) (hT : T = 1 + X * T ^ 3) (hG : G * (1 + 6 * X * T - 7 * X * T ^ 2) = 1) : (-4 * X + 27 * X ^ 2) * ((-4 + 54 * X) * derivative ℚ ((-36 + 211 * X + 216 * X ^ 2) * G) + (-4 * X + 27 * X ^ 2) * derivative ℚ (derivative ℚ ((-36 + 211 * X + 216 * X ^ 2) * G)))
    = (2748 * X - 42732 * X ^ 2 + 133164 * X ^ 3) + (52 * X - 4602 * X ^ 2 + 38718 * X ^ 3) * T + (-2826 * X ^ 2 + 37854 * X ^ 3 - 81648 * X ^ 4) * T ^ 2 := by
  have h := mod3_d T (T ^ 2) ((-36 + 211 * X + 216 * X ^ 2) * G) (-4 * X + 27 * X ^ 2) (-4 + 54 * X) (-2) (2 - 9 * X) (3 * X) (-6) (2) (4 - 18 * X)
    (-674 * X + 2322 * X ^ 2) (-26 * X + 918 * X ^ 2) (687 * X ^ 2 - 1296 * X ^ 3) (-674 + 4644 * X) (-26 + 1836 * X) (1374 * X - 3888 * X ^ 2) dl0 dl4 dl5 dl6
    (hB1 T G hT hG) (hB2 T G hT hG) (e1 T G hT hG)
  linear_combination h

/-- The second-order equation of H. -/
lemma ode2 (T G : PowerSeries ℚ) (hT : T = 1 + X * T ^ 3) (hG : G * (1 + 6 * X * T - 7 * X * T ^ 2) = 1) : (-1456 * X + 12104 * X ^ 2 + 35613 * X ^ 3 - 344088 * X ^ 4) * derivative ℚ (derivative ℚ ((-36 + 211 * X + 216 * X ^ 2) * G)) + (-728 + 8690 * X - 76464 * X ^ 2 + 344088 * X ^ 3) * derivative ℚ ((-36 + 211 * X + 216 * X ^ 2) * G)
    + (-3146 + 7890 * X - 305856 * X ^ 2) * ((-36 + 211 * X + 216 * X ^ 2) * G) = -14144 + 236256 * X - 1256148 * X ^ 2 + 2064528 * X ^ 3 := by
  have hm : (X ^ 3 * (-12 + 81 * X)) * ((-1456 * X + 12104 * X ^ 2 + 35613 * X ^ 3 - 344088 * X ^ 4) * derivative ℚ (derivative ℚ ((-36 + 211 * X + 216 * X ^ 2) * G)) + (-728 + 8690 * X - 76464 * X ^ 2 + 344088 * X ^ 3) * derivative ℚ ((-36 + 211 * X + 216 * X ^ 2) * G)
      + (-3146 + 7890 * X - 305856 * X ^ 2) * ((-36 + 211 * X + 216 * X ^ 2) * G) - (-14144 + 236256 * X - 1256148 * X ^ 2 + 2064528 * X ^ 3)) = 0 := by
    linear_combination (37752 * X ^ 3 - 349506 * X ^ 4 + 4309362 * X ^ 5 - 24774336 * X ^ 6) * e0 T G hT hG + (2184 * X ^ 2 - 39726 * X ^ 3 - 290142 * X ^ 4 + 3096792 * X ^ 5) * e1 T G hT hG + (1092 * X ^ 2 - 1707 * X ^ 3 - 38232 * X ^ 4) * e2 T G hT hG
  have := (mul_eq_zero.mp hm).resolve_left nz_c
  linear_combination this

lemma dH_eq (G : PowerSeries ℚ) : derivative ℚ ((-36 + 211 * X + 216 * X ^ 2) * G)
    = (211 + 432 * X) * G + (-36 + 211 * X + 216 * X ^ 2) * derivative ℚ G := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma ddH_eq (G : PowerSeries ℚ) : derivative ℚ (derivative ℚ ((-36 + 211 * X + 216 * X ^ 2) * G))
    = (432) * G + (422 + 864 * X) * derivative ℚ G + (-36 + 211 * X + 216 * X ^ 2) * derivative ℚ (derivative ℚ G) := by
  rw [dH_eq]
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

/-- The derived differential equation of G. -/
lemma hZ (T G : PowerSeries ℚ) (hT : T = 1 + X * T ^ 3) (hG : G * (1 + 6 * X * T - 7 * X * T ^ 2) = 1) : (-40352 - 57744 * X + 4845174 * X ^ 2 - 7876440 * X ^ 3 - 66064896 * X ^ 4) * G + (26208 - 1080880 * X + 8278950 * X ^ 2 - 1157490 * X ^ 3 - 58349160 * X ^ 4 - 222969024 * X ^ 5) * derivative ℚ G + (52416 * X - 742960 * X ^ 2 + 957380 * X ^ 3 + 22515975 * X ^ 4 - 64910160 * X ^ 5 - 74323008 * X ^ 6) * derivative ℚ (derivative ℚ G) = -14144 + 236256 * X - 1256148 * X ^ 2 + 2064528 * X ^ 3 := by
  have h := ode2 T G hT hG
  rw [ddH_eq, dH_eq] at h
  linear_combination h

/-- The differential equation in the form of the stated recurrence. -/
lemma hT3 (T G : PowerSeries ℚ) (hT : T = 1 + X * T ^ 3) (hG : G * (1 + 6 * X * T - 7 * X * T ^ 2) = 1) : (582 * X - 17088 * X ^ 2) * G + (-378 * X - 16542 * X ^ 2 - 103872 * X ^ 3) * derivative ℚ G + (2214 * X ^ 2 - 41109 * X ^ 3 - 78624 * X ^ 4) * derivative ℚ (derivative ℚ G) + (1980 * X ^ 3 - 11605 * X ^ 4 - 11880 * X ^ 5) * derivative ℚ (derivative ℚ (derivative ℚ G)) - (204 * X) = 0 := by
  have h0 := hZ T G hT hG
  have hp1 : (-40352 - 57744 * X + 4845174 * X ^ 2 - 7876440 * X ^ 3 - 66064896 * X ^ 4) * G + (26208 - 1080880 * X + 8278950 * X ^ 2 - 1157490 * X ^ 3 - 58349160 * X ^ 4 - 222969024 * X ^ 5) * derivative ℚ G + (52416 * X - 742960 * X ^ 2 + 957380 * X ^ 3 + 22515975 * X ^ 4 - 64910160 * X ^ 5 - 74323008 * X ^ 6) * derivative ℚ (derivative ℚ G) + (0) * derivative ℚ (derivative ℚ (derivative ℚ G)) = -14144 + 236256 * X - 1256148 * X ^ 2 + 2064528 * X ^ 3 := by linear_combination h0
  have h1 := ord3_d G (-40352 - 57744 * X + 4845174 * X ^ 2 - 7876440 * X ^ 3 - 66064896 * X ^ 4) (-57744 + 9690348 * X - 23629320 * X ^ 2 - 264259584 * X ^ 3) (26208 - 1080880 * X + 8278950 * X ^ 2 - 1157490 * X ^ 3 - 58349160 * X ^ 4 - 222969024 * X ^ 5) (-1080880 + 16557900 * X - 3472470 * X ^ 2 - 233396640 * X ^ 3 - 1114845120 * X ^ 4) (52416 * X - 742960 * X ^ 2 + 957380 * X ^ 3 + 22515975 * X ^ 4 - 64910160 * X ^ 5 - 74323008 * X ^ 6) (52416 - 1485920 * X + 2872140 * X ^ 2 + 90063900 * X ^ 3 - 324550800 * X ^ 4 - 445938048 * X ^ 5) (0) (0) (-14144 + 236256 * X - 1256148 * X ^ 2 + 2064528 * X ^ 3) (236256 - 2512296 * X + 6193584 * X ^ 2) dl9 dl10 dl11 dl12 dl13 hp1
  have hm : (X ^ 0 * (-5824 + 87728 * X - 184356 * X ^ 2 - 2337903 * X ^ 3 + 9290376 * X ^ 4)) * ((582 * X - 17088 * X ^ 2) * G + (-378 * X - 16542 * X ^ 2 - 103872 * X ^ 3) * derivative ℚ G + (2214 * X ^ 2 - 41109 * X ^ 3 - 78624 * X ^ 4) * derivative ℚ (derivative ℚ G) + (1980 * X ^ 3 - 11605 * X ^ 4 - 11880 * X ^ 5) * derivative ℚ (derivative ℚ (derivative ℚ G)) - (204 * X)) = 0 := by
    linear_combination (84 * X - 3537 * X ^ 2) * h0 + (-220 * X ^ 2 + 1485 * X ^ 3) * h1
  exact (mul_eq_zero.mp hm).resolve_left nz_g

lemma hTC (T G : PowerSeries ℚ) (hT : T = 1 + X * T ^ 3) (hG : G * (1 + 6 * X * T - 7 * X * T ^ 2) = 1) : C (582 : ℚ) * (X ^ 1 * (G)) + C (-17088 : ℚ) * (X ^ 2 * (G)) + C (1368 : ℚ) * (X ^ 0 * (X * derivative ℚ G)) + C (1357 : ℚ) * (X ^ 1 * (X * derivative ℚ G)) + C (-49008 : ℚ) * (X ^ 2 * (X * derivative ℚ G)) + C (-3726 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) + C (-6294 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) + C (-42984 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) + C (1980 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (-11605 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (-11880 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) - (C (204 : ℚ) * X ^ 1) = 0 := by
  have h := hT3 T G hT hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h + (-3726 - 6294 * X - 42984 * X ^ 2) * theta2 G + (1980 - 11605 * X - 11880 * X ^ 2) * theta3 G

lemma hrec (T G : PowerSeries ℚ) (hT : T = 1 + X * T ^ 3) (hG : G * (1 + 6 * X * T - 7 * X * T ^ 2) = 1) (N : ℕ) : ((1368) * ((N : ℚ) + 2) ^ 1 + (-3726) * ((N : ℚ) + 2) ^ 2 + (1980) * ((N : ℚ) + 2) ^ 3) * coeff (N + 2) G + ((4536) * ((N : ℚ) + 2) ^ 0 + (-20870) * ((N : ℚ) + 2) ^ 1 + (28521) * ((N : ℚ) + 2) ^ 2 + (-11605) * ((N : ℚ) + 2) ^ 3) * coeff (N + 1) G + ((4032) * ((N : ℚ) + 2) ^ 0 + (-19632) * ((N : ℚ) + 2) ^ 1 + (28296) * ((N : ℚ) + 2) ^ 2 + (-11880) * ((N : ℚ) + 2) ^ 3) * coeff (N + 0) G = 0 := by
  have h := congrArg (coeff (N + 2)) (hTC T G hT hG)
  have e1_0 : coeff (N + 2) (X ^ 1 * (G)) = ((N : ℚ) + 1) ^ 0 * coeff (N + 1) G := by
    rw [show N + 2 = N + 1 + 1 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e2_0 : coeff (N + 2) (X ^ 2 * (G)) = ((N : ℚ) + 0) ^ 0 * coeff (N + 0) G := by
    rw [show N + 2 = N + 0 + 2 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e0_1 : coeff (N + 2) (X ^ 0 * (X * derivative ℚ G)) = ((N : ℚ) + 2) ^ 1 * coeff (N + 2) G := by
    rw [show N + 2 = N + 2 + 0 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e1_1 : coeff (N + 2) (X ^ 1 * (X * derivative ℚ G)) = ((N : ℚ) + 1) ^ 1 * coeff (N + 1) G := by
    rw [show N + 2 = N + 1 + 1 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e2_1 : coeff (N + 2) (X ^ 2 * (X * derivative ℚ G)) = ((N : ℚ) + 0) ^ 1 * coeff (N + 0) G := by
    rw [show N + 2 = N + 0 + 2 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e0_2 : coeff (N + 2) (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 2) ^ 2 * coeff (N + 2) G := by
    rw [show N + 2 = N + 2 + 0 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e1_2 : coeff (N + 2) (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 1) ^ 2 * coeff (N + 1) G := by
    rw [show N + 2 = N + 1 + 1 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e2_2 : coeff (N + 2) (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 0) ^ 2 * coeff (N + 0) G := by
    rw [show N + 2 = N + 0 + 2 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e0_3 : coeff (N + 2) (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 2) ^ 3 * coeff (N + 2) G := by
    rw [show N + 2 = N + 2 + 0 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e1_3 : coeff (N + 2) (X ^ 1 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 1) ^ 3 * coeff (N + 1) G := by
    rw [show N + 2 = N + 1 + 1 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e2_3 : coeff (N + 2) (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 0) ^ 3 * coeff (N + 0) G := by
    rw [show N + 2 = N + 0 + 2 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have s1 : coeff (N + 2) (X ^ 1 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [map_add, map_sub, coeff_C_mul, e1_0, e2_0, e0_1, e1_1, e2_1, e0_2, e1_2, e2_2, e0_3, e1_3, e2_3, s1, map_zero, mul_zero, sub_zero, add_zero] at h
  linear_combination h

end OMA.P226751

theorem OMA.solution : type_of% @OMA.S_oeis_a226751.main := by
  intro T G hT hG n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
  have h := OMA.P226751.hrec T G hT hG N
  have t1 : N + 2 - 1 = N + 1 := by omega
  have t2 : N + 2 - 2 = N + 0 := by omega
  simp only [t1, t2]
  push_cast
  linear_combination h
