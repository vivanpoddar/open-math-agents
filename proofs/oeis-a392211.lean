import OMAStatements.S_oeis_a392211
import Mathlib

namespace OMA.P392211

open PowerSeries

set_option maxHeartbeats 3200000 in
lemma dOfNat (m : ℕ) [m.AtLeastTwo] : derivative ℚ (ofNat(m) : PowerSeries ℚ) = 0 := by
  rw [← Nat.cast_ofNat (R := PowerSeries ℚ)]
  exact Derivation.map_natCast _ _

set_option maxHeartbeats 3200000 in
lemma modk_d (B1 B2 B3 Q K a b c d a' b' c' d' m10 m11 m12 m13 m20 m21 m22 m23 m30 m31 m32 m33 : PowerSeries ℚ)
    (ha : derivative ℚ a = a') (hb : derivative ℚ b = b') (hc : derivative ℚ c = c') (hd : derivative ℚ d = d')
    (h1 : K * derivative ℚ B1 = m10 + m11 * B1 + m12 * B2 + m13 * B3) (h2 : K * derivative ℚ B2 = m20 + m21 * B1 + m22 * B2 + m23 * B3) (h3 : K * derivative ℚ B3 = m30 + m31 * B1 + m32 * B2 + m33 * B3)
    (e : Q = a + b * B1 + c * B2 + d * B3) :
    K * derivative ℚ Q = (a' * K + b * m10 + c * m20 + d * m30) + (b' * K + b * m11 + c * m21 + d * m31) * B1 + (c' * K + b * m12 + c * m22 + d * m32) * B2 + (d' * K + b * m13 + c * m23 + d * m33) * B3 := by
  have h := congrArg (derivative ℚ) e
  simp only [map_add, Derivation.leibniz, smul_eq_mul] at h
  rw [ha, hb, hc, hd] at h
  linear_combination K * h + b * h1 + c * h2 + d * h3

set_option maxHeartbeats 3200000 in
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

set_option maxHeartbeats 3200000 in
lemma ord4_d (G z0 z0' z1 z1' z2 z2' z3 z3' z4 z4' v v' : PowerSeries ℚ) (h0 : derivative ℚ z0 = z0')
    (h1 : derivative ℚ z1 = z1') (h2 : derivative ℚ z2 = z2') (h3 : derivative ℚ z3 = z3')
    (h4 : derivative ℚ z4 = z4') (hv : derivative ℚ v = v')
    (h : z0 * G + z1 * derivative ℚ G + z2 * derivative ℚ (derivative ℚ G)
      + z3 * derivative ℚ (derivative ℚ (derivative ℚ G))
      + z4 * derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))) = v) :
    z0' * G + (z0 + z1') * derivative ℚ G + (z1 + z2') * derivative ℚ (derivative ℚ G)
      + (z2 + z3') * derivative ℚ (derivative ℚ (derivative ℚ G))
      + (z3 + z4') * derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))
      + z4 * derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) = v' := by
  have h' := congrArg (derivative ℚ) h
  simp only [map_add, Derivation.leibniz, smul_eq_mul] at h'
  rw [h0, h1, h2, h3, h4, hv] at h'
  linear_combination h'

set_option maxHeartbeats 3200000 in
lemma coeff_theta (F : PowerSeries ℚ) (k : ℕ) : coeff k (X * derivative ℚ F) = (k : ℚ) * coeff k F := by
  rcases k with _ | k
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

set_option maxHeartbeats 3200000 in
lemma theta2 (G : PowerSeries ℚ) : X * derivative ℚ (X * derivative ℚ G)
    = X * derivative ℚ G + X ^ 2 * derivative ℚ (derivative ℚ G) := by
  rw [Derivation.leibniz, derivative_X]
  simp only [smul_eq_mul]
  ring

set_option maxHeartbeats 3200000 in
lemma theta3 (G : PowerSeries ℚ) : X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))
    = X * derivative ℚ G + 3 * X ^ 2 * derivative ℚ (derivative ℚ G)
      + X ^ 3 * derivative ℚ (derivative ℚ (derivative ℚ G)) := by
  rw [theta2]
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul, nsmul_eq_mul,
    Derivation.map_one_eq_zero, mul_zero, add_zero]
  push_cast
  ring

set_option maxHeartbeats 3200000 in
lemma theta4 (G : PowerSeries ℚ) : X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))
    = X * derivative ℚ G + 7 * X ^ 2 * derivative ℚ (derivative ℚ G)
      + 6 * X ^ 3 * derivative ℚ (derivative ℚ (derivative ℚ G))
      + X ^ 4 * derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))) := by
  rw [theta3]
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul, nsmul_eq_mul,
    Derivation.map_one_eq_zero, mul_zero, add_zero, dOfNat, zero_mul, map_zero]
  push_cast
  ring

set_option maxHeartbeats 3200000 in
lemma theta5 (G : PowerSeries ℚ) :
    X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))
    = X * derivative ℚ G + 15 * X ^ 2 * derivative ℚ (derivative ℚ G)
      + 25 * X ^ 3 * derivative ℚ (derivative ℚ (derivative ℚ G))
      + 10 * X ^ 4 * derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))
      + X ^ 5 * derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) := by
  rw [theta4]
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul, nsmul_eq_mul,
    Derivation.map_one_eq_zero, mul_zero, add_zero, dOfNat, zero_mul, map_zero]
  push_cast
  ring

set_option maxHeartbeats 3200000 in
lemma dl0 : derivative ℚ (256 - 9419 * X ^ 2 + 6400 * X ^ 4 : PowerSeries ℚ) = -18838 * X + 25600 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 3200000 in
lemma dl1 : derivative ℚ (-2832000 - 3450600 * X + 9600000 * X ^ 2 + 1920000 * X ^ 3 : PowerSeries ℚ) = -3450600 + 19200000 * X + 5760000 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 3200000 in
lemma dl2 : derivative ℚ (-7788000 + 6905130 * X + 15139200 * X ^ 2 - 48840000 * X ^ 3 - 23040000 * X ^ 4 + 3072000 * X ^ 5 : PowerSeries ℚ) = 6905130 + 30278400 * X - 146520000 * X ^ 2 - 92160000 * X ^ 3 + 15360000 * X ^ 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 3200000 in
lemma dl3 : derivative ℚ (679680 - 18777156 * X + 49523370 * X ^ 2 + 49792800 * X ^ 3 - 84960000 * X ^ 4 - 61440000 * X ^ 5 + 12288000 * X ^ 6 : PowerSeries ℚ) = -18777156 + 99046740 * X + 149378400 * X ^ 2 - 339840000 * X ^ 3 - 307200000 * X ^ 4 + 73728000 * X ^ 5 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 3200000 in
lemma dl4 : derivative ℚ (181248 - 679680 * X - 7283052 * X ^ 2 + 25171285 * X ^ 3 + 27136800 * X ^ 4 - 23020160 * X ^ 5 - 15360000 * X ^ 6 + 4096000 * X ^ 7 : PowerSeries ℚ) = -679680 - 14566104 * X + 75513855 * X ^ 2 + 108547200 * X ^ 3 - 115100800 * X ^ 4 - 92160000 * X ^ 5 + 28672000 * X ^ 6 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 3200000 in
lemma dl5 : derivative ℚ (-991200 - 1207710 * X + 3360000 * X ^ 2 + 672000 * X ^ 3 : PowerSeries ℚ) = -1207710 + 6720000 * X + 2016000 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 3200000 in
lemma dl6 : derivative ℚ (0 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 3200000 in
lemma dl7 : derivative ℚ (1 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 3200000 in
lemma dl8 : derivative ℚ (256 + 232 * X - 1470 * X ^ 2 - 1920 * X ^ 3 : PowerSeries ℚ) = 232 - 2940 * X - 5760 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 3200000 in
lemma dl9 : derivative ℚ (280 - 789 * X + 7340 * X ^ 2 + 4800 * X ^ 3 : PowerSeries ℚ) = -789 + 14680 * X + 14400 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 3200000 in
lemma dl10 : derivative ℚ (-3600 - 9405 * X - 4800 * X ^ 2 : PowerSeries ℚ) = -9405 - 9600 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 3200000 in
lemma dl11 : derivative ℚ (3000 + 10450 * X + 4000 * X ^ 2 : PowerSeries ℚ) = 10450 + 8000 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 3200000 in
lemma dl12 : derivative ℚ (131072 - 2833664 * X - 7683576 * X ^ 2 + 32664080 * X ^ 3 + 49197040 * X ^ 4 - 29376000 * X ^ 5 - 41472000 * X ^ 6 : PowerSeries ℚ) = -2833664 - 15367152 * X + 97992240 * X ^ 2 + 196788160 * X ^ 3 - 146880000 * X ^ 4 - 248832000 * X ^ 5 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 3200000 in
lemma dl13 : derivative ℚ (-22784 - 1101320 * X + 10113082 * X ^ 2 - 122065460 * X ^ 3 - 123696800 * X ^ 4 + 132352000 * X ^ 5 + 107520000 * X ^ 6 : PowerSeries ℚ) = -1101320 + 20226164 * X - 366196380 * X ^ 2 - 494787200 * X ^ 3 + 661760000 * X ^ 4 + 645120000 * X ^ 5 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 3200000 in
lemma dl14 : derivative ℚ (-1831680 + 32218800 * X + 155978640 * X ^ 2 + 61296600 * X ^ 3 - 166176000 * X ^ 4 - 103680000 * X ^ 5 : PowerSeries ℚ) = 32218800 + 311957280 * X + 183889800 * X ^ 2 - 664704000 * X ^ 3 - 518400000 * X ^ 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 3200000 in
lemma dl15 : derivative ℚ (1715200 - 26721000 * X - 161535850 * X ^ 2 - 55790000 * X ^ 3 + 176640000 * X ^ 4 + 89600000 * X ^ 5 : PowerSeries ℚ) = -26721000 - 323071700 * X - 167370000 * X ^ 2 + 706560000 * X ^ 3 + 448000000 * X ^ 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 3200000 in
lemma nz_fu : (1 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

set_option maxHeartbeats 3200000 in
lemma nz_f : (X ^ 0 * (1) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_fu

set_option maxHeartbeats 3200000 in
lemma nz_wu : (9 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

set_option maxHeartbeats 3200000 in
lemma nz_w : (X ^ 0 * (9) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_wu

set_option maxHeartbeats 3200000 in
lemma nz_cu : (65536 - 4822528 * X ^ 2 + 91994361 * X ^ 4 - 120563200 * X ^ 6 + 40960000 * X ^ 8 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

set_option maxHeartbeats 3200000 in
lemma nz_c : (X ^ 0 * (65536 - 4822528 * X ^ 2 + 91994361 * X ^ 4 - 120563200 * X ^ 6 + 40960000 * X ^ 8) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_cu

set_option maxHeartbeats 3200000 in
lemma nz_gu : (708 - 2655 * X - 2400 * X ^ 2 + 640 * X ^ 3 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

set_option maxHeartbeats 3200000 in
lemma nz_g : (X ^ 0 * (708 - 2655 * X - 2400 * X ^ 2 + 640 * X ^ 3) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_gu

set_option maxHeartbeats 3200000 in
lemma nz_2u : (1 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

set_option maxHeartbeats 3200000 in
lemma nz_2 : (X ^ 0 * (1) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_2u

set_option maxHeartbeats 3200000 in
lemma nz_3u : (1 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

set_option maxHeartbeats 3200000 in
lemma nz_3 : (X ^ 0 * (1) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_3u

set_option maxHeartbeats 3200000 in
lemma hB1 (T G : PowerSeries ℚ) (hT : 25 * T ^ 4 - 35 * T ^ 3 + (7 + 20 * X) * T ^ 2 + (3 - 14 * X) * T - (3 * X - 4 * X ^ 2) = 0) (hG : G = T) : (256 - 9419 * X ^ 2 + 6400 * X ^ 4) * derivative ℚ T = (256 + 232 * X - 1470 * X ^ 2 - 1920 * X ^ 3) + (280 - 789 * X + 7340 * X ^ 2 + 4800 * X ^ 3) * T + (-3600 - 9405 * X - 4800 * X ^ 2) * T ^ 2 + (3000 + 10450 * X + 4000 * X ^ 2) * T ^ 3 := by
  have h := congrArg (derivative ℚ) hT
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, dOfNat, Derivation.map_natCast, Derivation.map_one_eq_zero,
    Nat.reduceSub, pow_one] at h
  have hm : (X ^ 0 * (9)) * ((256 - 9419 * X ^ 2 + 6400 * X ^ 4) * derivative ℚ T - ((256 + 232 * X - 1470 * X ^ 2 - 1920 * X ^ 3) + (280 - 789 * X + 7340 * X ^ 2 + 4800 * X ^ 3) * T + (-3600 - 9405 * X - 4800 * X ^ 2) * T ^ 2 + (3000 + 10450 * X + 4000 * X ^ 2) * T ^ 3)) = 0 := by
    linear_combination (768 + 2744 * T - 15120 * T ^ 2 + 11800 * T ^ 3 - 2744 * X - 10955 * X * T + 15675 * X * T ^ 2 + 8130 * X ^ 2 - 800 * X ^ 2 * T + 30000 * X ^ 2 * T ^ 2 - 40000 * X ^ 2 * T ^ 3 + 800 * X ^ 3 - 16000 * X ^ 3 * T) * h + (5488 - 6328 * derivative ℚ T - 9440 * T + 43960 * T * derivative ℚ T - 47200 * T ^ 2 * derivative ℚ T - 12540 * X + 40755 * X * derivative ℚ T - 62700 * X * T * derivative ℚ T - 1600 * X ^ 2 + 17200 * X ^ 2 * derivative ℚ T + 32000 * X ^ 2 * T - 64000 * X ^ 2 * T * derivative ℚ T + 160000 * X ^ 2 * T ^ 2 * derivative ℚ T) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_w
  linear_combination this

set_option maxHeartbeats 3200000 in
lemma hB2 (T G : PowerSeries ℚ) (hT : 25 * T ^ 4 - 35 * T ^ 3 + (7 + 20 * X) * T ^ 2 + (3 - 14 * X) * T - (3 * X - 4 * X ^ 2) = 0) (hG : G = T) : (256 - 9419 * X ^ 2 + 6400 * X ^ 4) * derivative ℚ (T ^ 2) = (720 * X + 1548 * X ^ 2 - 2384 * X ^ 3 - 1280 * X ^ 4) + (-208 + 1316 * X + 7804 * X ^ 2 + 640 * X ^ 3) * T + (-1120 - 12230 * X - 4280 * X ^ 2 + 3200 * X ^ 3) * T ^ 2 + (1200 + 10450 * X + 1600 * X ^ 2) * T ^ 3 := by
  have hd : derivative ℚ (T ^ 2) = 2 * T ^ 1 * derivative ℚ T := by
    rw [Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.reduceSub, pow_one]
    try push_cast
    try ring
  rw [hd]
  have hm : (X ^ 0 * (1)) * ((256 - 9419 * X ^ 2 + 6400 * X ^ 4) * (2 * T ^ 1 * derivative ℚ T) - ((720 * X + 1548 * X ^ 2 - 2384 * X ^ 3 - 1280 * X ^ 4) + (-208 + 1316 * X + 7804 * X ^ 2 + 640 * X ^ 3) * T + (-1120 - 12230 * X - 4280 * X ^ 2 + 3200 * X ^ 3) * T ^ 2 + (1200 + 10450 * X + 1600 * X ^ 2) * T ^ 3)) = 0 := by
    linear_combination (2 * T) * hB1 T G hT hG + (240 + 836 * X + 320 * X ^ 2) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_2
  linear_combination this

set_option maxHeartbeats 3200000 in
lemma hB3 (T G : PowerSeries ℚ) (hT : 25 * T ^ 4 - 35 * T ^ 3 + (7 + 20 * X) * T ^ 2 + (3 - 14 * X) * T - (3 * X - 4 * X ^ 2) = 0) (hG : G = T) : (256 - 9419 * X ^ 2 + 6400 * X ^ 4) * derivative ℚ (T ^ 3) = (216 * X + 1593 * X ^ 2 - 2220 * X ^ 3 - 384 * X ^ 4) + (-216 + 207 * X + 10812 * X ^ 2 - 2232 * X ^ 3 - 1920 * X ^ 4) * T + (-816 - 3855 * X - 1506 * X ^ 2 - 960 * X ^ 3) * T ^ 2 + (840 + 3600 * X - 3060 * X ^ 2 + 4800 * X ^ 3) * T ^ 3 := by
  have hd : derivative ℚ (T ^ 3) = 3 * T ^ 2 * derivative ℚ T := by
    rw [Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.reduceSub, pow_one]
    try push_cast
    try ring
  rw [hd]
  have hm : (X ^ 0 * (1)) * ((256 - 9419 * X ^ 2 + 6400 * X ^ 4) * (3 * T ^ 2 * derivative ℚ T) - ((216 * X + 1593 * X ^ 2 - 2220 * X ^ 3 - 384 * X ^ 4) + (-216 + 207 * X + 10812 * X ^ 2 - 2232 * X ^ 3 - 1920 * X ^ 4) * T + (-816 - 3855 * X - 1506 * X ^ 2 - 960 * X ^ 3) * T ^ 2 + (840 + 3600 * X - 3060 * X ^ 2 + 4800 * X ^ 3) * T ^ 3)) = 0 := by
    linear_combination (3 * T ^ 2) * hB1 T G hT hG + (72 + 360 * T + 627 * X + 1254 * X * T + 96 * X ^ 2 + 480 * X ^ 2 * T) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_3
  linear_combination this

set_option maxHeartbeats 3200000 in
lemma e0 (T G : PowerSeries ℚ) (hT : 25 * T ^ 4 - 35 * T ^ 3 + (7 + 20 * X) * T ^ 2 + (3 - 14 * X) * T - (3 * X - 4 * X ^ 2) = 0) (hG : G = T) : ((1) * G) = (0) + (1) * T + (0) * T ^ 2 + (0) * T ^ 3 := by
  have hm : (X ^ 0 * (1)) * (((1) * G) - ((0) + (1) * T + (0) * T ^ 2 + (0) * T ^ 3)) = 0 := by
    linear_combination (1) * hG + (0) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_f
  linear_combination this

set_option maxHeartbeats 3200000 in
lemma e1 (T G : PowerSeries ℚ) (hT : 25 * T ^ 4 - 35 * T ^ 3 + (7 + 20 * X) * T ^ 2 + (3 - 14 * X) * T - (3 * X - 4 * X ^ 2) = 0) (hG : G = T) : ((256 - 9419 * X ^ 2 + 6400 * X ^ 4) * derivative ℚ ((1) * G)) = (256 + 232 * X - 1470 * X ^ 2 - 1920 * X ^ 3) + (280 - 789 * X + 7340 * X ^ 2 + 4800 * X ^ 3) * T + (-3600 - 9405 * X - 4800 * X ^ 2) * T ^ 2 + (3000 + 10450 * X + 4000 * X ^ 2) * T ^ 3 := by
  have h := modk_d T (T ^ 2) (T ^ 3) ((1) * G) (256 - 9419 * X ^ 2 + 6400 * X ^ 4) (0) (1) (0) (0) (0) (0) (0) (0) (256 + 232 * X - 1470 * X ^ 2 - 1920 * X ^ 3) (280 - 789 * X + 7340 * X ^ 2 + 4800 * X ^ 3) (-3600 - 9405 * X - 4800 * X ^ 2) (3000 + 10450 * X + 4000 * X ^ 2) (720 * X + 1548 * X ^ 2 - 2384 * X ^ 3 - 1280 * X ^ 4) (-208 + 1316 * X + 7804 * X ^ 2 + 640 * X ^ 3) (-1120 - 12230 * X - 4280 * X ^ 2 + 3200 * X ^ 3) (1200 + 10450 * X + 1600 * X ^ 2) (216 * X + 1593 * X ^ 2 - 2220 * X ^ 3 - 384 * X ^ 4) (-216 + 207 * X + 10812 * X ^ 2 - 2232 * X ^ 3 - 1920 * X ^ 4) (-816 - 3855 * X - 1506 * X ^ 2 - 960 * X ^ 3) (840 + 3600 * X - 3060 * X ^ 2 + 4800 * X ^ 3)
    dl6 dl7 dl6 dl6 (hB1 T G hT hG) (hB2 T G hT hG) (hB3 T G hT hG) (e0 T G hT hG)
  linear_combination h

set_option maxHeartbeats 3200000 in
lemma e2 (T G : PowerSeries ℚ) (hT : 25 * T ^ 4 - 35 * T ^ 3 + (7 + 20 * X) * T ^ 2 + (3 - 14 * X) * T - (3 * X - 4 * X ^ 2) = 0) (hG : G = T) : ((256 - 9419 * X ^ 2 + 6400 * X ^ 4) * derivative ℚ ((256 - 9419 * X ^ 2 + 6400 * X ^ 4) * derivative ℚ ((1) * G))) = (131072 - 2833664 * X - 7683576 * X ^ 2 + 32664080 * X ^ 3 + 49197040 * X ^ 4 - 29376000 * X ^ 5 - 41472000 * X ^ 6) + (-22784 - 1101320 * X + 10113082 * X ^ 2 - 122065460 * X ^ 3 - 123696800 * X ^ 4 + 132352000 * X ^ 5 + 107520000 * X ^ 6) * T + (-1831680 + 32218800 * X + 155978640 * X ^ 2 + 61296600 * X ^ 3 - 166176000 * X ^ 4 - 103680000 * X ^ 5) * T ^ 2 + (1715200 - 26721000 * X - 161535850 * X ^ 2 - 55790000 * X ^ 3 + 176640000 * X ^ 4 + 89600000 * X ^ 5) * T ^ 3 := by
  have h := modk_d T (T ^ 2) (T ^ 3) ((256 - 9419 * X ^ 2 + 6400 * X ^ 4) * derivative ℚ ((1) * G)) (256 - 9419 * X ^ 2 + 6400 * X ^ 4) (256 + 232 * X - 1470 * X ^ 2 - 1920 * X ^ 3) (280 - 789 * X + 7340 * X ^ 2 + 4800 * X ^ 3) (-3600 - 9405 * X - 4800 * X ^ 2) (3000 + 10450 * X + 4000 * X ^ 2) (232 - 2940 * X - 5760 * X ^ 2) (-789 + 14680 * X + 14400 * X ^ 2) (-9405 - 9600 * X) (10450 + 8000 * X) (256 + 232 * X - 1470 * X ^ 2 - 1920 * X ^ 3) (280 - 789 * X + 7340 * X ^ 2 + 4800 * X ^ 3) (-3600 - 9405 * X - 4800 * X ^ 2) (3000 + 10450 * X + 4000 * X ^ 2) (720 * X + 1548 * X ^ 2 - 2384 * X ^ 3 - 1280 * X ^ 4) (-208 + 1316 * X + 7804 * X ^ 2 + 640 * X ^ 3) (-1120 - 12230 * X - 4280 * X ^ 2 + 3200 * X ^ 3) (1200 + 10450 * X + 1600 * X ^ 2) (216 * X + 1593 * X ^ 2 - 2220 * X ^ 3 - 384 * X ^ 4) (-216 + 207 * X + 10812 * X ^ 2 - 2232 * X ^ 3 - 1920 * X ^ 4) (-816 - 3855 * X - 1506 * X ^ 2 - 960 * X ^ 3) (840 + 3600 * X - 3060 * X ^ 2 + 4800 * X ^ 3)
    dl8 dl9 dl10 dl11 (hB1 T G hT hG) (hB2 T G hT hG) (hB3 T G hT hG) (e1 T G hT hG)
  linear_combination h

set_option maxHeartbeats 3200000 in
lemma e3 (T G : PowerSeries ℚ) (hT : 25 * T ^ 4 - 35 * T ^ 3 + (7 + 20 * X) * T ^ 2 + (3 - 14 * X) * T - (3 * X - 4 * X ^ 2) = 0) (hG : G = T) : ((256 - 9419 * X ^ 2 + 6400 * X ^ 4) * derivative ℚ ((256 - 9419 * X ^ 2 + 6400 * X ^ 4) * derivative ℚ ((256 - 9419 * X ^ 2 + 6400 * X ^ 4) * derivative ℚ ((1) * G)))) = (-731250688 - 5169541120 * X + 71465902848 * X ^ 2 + 253161144312 * X ^ 3 - 1051054749750 * X ^ 4 - 1970096384640 * X ^ 5 + 2293994704000 * X ^ 6 + 3600300544000 * X ^ 7 - 1159065600000 * X ^ 8 - 1700659200000 * X ^ 9) + (-277811200 + 1902286080 * X - 36272378360 * X ^ 2 - 238867986324 * X ^ 3 + 3355412025000 * X ^ 4 + 4449161016000 * X ^ 5 - 9175942688000 * X ^ 6 - 9183997440000 * X ^ 7 + 5054259200000 * X ^ 8 + 4472832000000 * X ^ 9) * T + (8981913600 + 85548729600 * X - 610985698800 * X ^ 2 - 4172069611980 * X ^ 3 - 901948125600 * X ^ 4 + 11400458616000 * X ^ 5 + 6639125760000 * X ^ 6 - 6293145600000 * X ^ 7 - 4251648000000 * X ^ 8) * T ^ 2 + (-7666176000 - 82997824000 * X + 511373609000 * X ^ 2 + 4175661097200 * X ^ 3 + 918186096000 * X ^ 4 - 11762952240000 * X ^ 5 - 5915116800000 * X ^ 6 + 6582784000000 * X ^ 7 + 3727360000000 * X ^ 8) * T ^ 3 := by
  have h := modk_d T (T ^ 2) (T ^ 3) ((256 - 9419 * X ^ 2 + 6400 * X ^ 4) * derivative ℚ ((256 - 9419 * X ^ 2 + 6400 * X ^ 4) * derivative ℚ ((1) * G))) (256 - 9419 * X ^ 2 + 6400 * X ^ 4) (131072 - 2833664 * X - 7683576 * X ^ 2 + 32664080 * X ^ 3 + 49197040 * X ^ 4 - 29376000 * X ^ 5 - 41472000 * X ^ 6) (-22784 - 1101320 * X + 10113082 * X ^ 2 - 122065460 * X ^ 3 - 123696800 * X ^ 4 + 132352000 * X ^ 5 + 107520000 * X ^ 6) (-1831680 + 32218800 * X + 155978640 * X ^ 2 + 61296600 * X ^ 3 - 166176000 * X ^ 4 - 103680000 * X ^ 5) (1715200 - 26721000 * X - 161535850 * X ^ 2 - 55790000 * X ^ 3 + 176640000 * X ^ 4 + 89600000 * X ^ 5) (-2833664 - 15367152 * X + 97992240 * X ^ 2 + 196788160 * X ^ 3 - 146880000 * X ^ 4 - 248832000 * X ^ 5) (-1101320 + 20226164 * X - 366196380 * X ^ 2 - 494787200 * X ^ 3 + 661760000 * X ^ 4 + 645120000 * X ^ 5) (32218800 + 311957280 * X + 183889800 * X ^ 2 - 664704000 * X ^ 3 - 518400000 * X ^ 4) (-26721000 - 323071700 * X - 167370000 * X ^ 2 + 706560000 * X ^ 3 + 448000000 * X ^ 4) (256 + 232 * X - 1470 * X ^ 2 - 1920 * X ^ 3) (280 - 789 * X + 7340 * X ^ 2 + 4800 * X ^ 3) (-3600 - 9405 * X - 4800 * X ^ 2) (3000 + 10450 * X + 4000 * X ^ 2) (720 * X + 1548 * X ^ 2 - 2384 * X ^ 3 - 1280 * X ^ 4) (-208 + 1316 * X + 7804 * X ^ 2 + 640 * X ^ 3) (-1120 - 12230 * X - 4280 * X ^ 2 + 3200 * X ^ 3) (1200 + 10450 * X + 1600 * X ^ 2) (216 * X + 1593 * X ^ 2 - 2220 * X ^ 3 - 384 * X ^ 4) (-216 + 207 * X + 10812 * X ^ 2 - 2232 * X ^ 3 - 1920 * X ^ 4) (-816 - 3855 * X - 1506 * X ^ 2 - 960 * X ^ 3) (840 + 3600 * X - 3060 * X ^ 2 + 4800 * X ^ 3)
    dl12 dl13 dl14 dl15 (hB1 T G hT hG) (hB2 T G hT hG) (hB3 T G hT hG) (e2 T G hT hG)
  linear_combination h

set_option maxHeartbeats 3200000 in
lemma hZ (T G : PowerSeries ℚ) (hT : 25 * T ^ 4 - 35 * T ^ 3 + (7 + 20 * X) * T ^ 2 + (3 - 14 * X) * T - (3 * X - 4 * X ^ 2) = 0) (hG : G = T) : (-2832000 - 3450600 * X + 9600000 * X ^ 2 + 1920000 * X ^ 3) * G + (-7788000 + 6905130 * X + 15139200 * X ^ 2 - 48840000 * X ^ 3 - 23040000 * X ^ 4 + 3072000 * X ^ 5) * derivative ℚ G + (679680 - 18777156 * X + 49523370 * X ^ 2 + 49792800 * X ^ 3 - 84960000 * X ^ 4 - 61440000 * X ^ 5 + 12288000 * X ^ 6) * derivative ℚ (derivative ℚ G) + (181248 - 679680 * X - 7283052 * X ^ 2 + 25171285 * X ^ 3 + 27136800 * X ^ 4 - 23020160 * X ^ 5 - 15360000 * X ^ 6 + 4096000 * X ^ 7) * derivative ℚ (derivative ℚ (derivative ℚ G)) = -991200 - 1207710 * X + 3360000 * X ^ 2 + 672000 * X ^ 3 := by
  have h : (-185597952000 - 226138521600 * X + 14286544896000 * X ^ 2 + 16766444236800 * X ^ 3 - 306824299152000 * X ^ 4 - 326694995826600 * X ^ 5 + 1224580848000000 * X ^ 6 + 592644551040000 * X ^ 7 - 1273405440000000 * X ^ 8 - 372817920000000 * X ^ 9 + 393216000000000 * X ^ 10 + 78643200000000 * X ^ 11) * ((1) * G) + (1420621824 + 1767713280 * X + 74885028000 * X ^ 2 - 520005928220 * X ^ 3 - 778221273600 * X ^ 4 + 845678658240 * X ^ 5 + 1065960960000 * X ^ 6 - 804473856000 * X ^ 7 - 540672000000 * X ^ 8 + 229376000000 * X ^ 9) * ((256 - 9419 * X ^ 2 + 6400 * X ^ 4) * derivative ℚ ((1) * G)) + (679680 + 21234756 * X - 100521300 * X ^ 2 - 140215200 * X ^ 3 + 155112960 * X ^ 4 + 122880000 * X ^ 5 - 36864000 * X ^ 6) * ((256 - 9419 * X ^ 2 + 6400 * X ^ 4) * derivative ℚ ((256 - 9419 * X ^ 2 + 6400 * X ^ 4) * derivative ℚ ((1) * G))) + (708 - 2655 * X - 2400 * X ^ 2 + 640 * X ^ 3) * ((256 - 9419 * X ^ 2 + 6400 * X ^ 4) * derivative ℚ ((256 - 9419 * X ^ 2 + 6400 * X ^ 4) * derivative ℚ ((256 - 9419 * X ^ 2 + 6400 * X ^ 4) * derivative ℚ ((1) * G)))) = -64959283200 - 79148482560 * X + 5000290713600 * X ^ 2 + 5868255482880 * X ^ 3 - 107388504703200 * X ^ 4 - 114343248539310 * X ^ 5 + 428603296800000 * X ^ 6 + 207425592864000 * X ^ 7 - 445691904000000 * X ^ 8 - 130486272000000 * X ^ 9 + 137625600000000 * X ^ 10 + 27525120000000 * X ^ 11 := by
    linear_combination (-185597952000 - 226138521600 * X + 14286544896000 * X ^ 2 + 16766444236800 * X ^ 3 - 306824299152000 * X ^ 4 - 326694995826600 * X ^ 5 + 1224580848000000 * X ^ 6 + 592644551040000 * X ^ 7 - 1273405440000000 * X ^ 8 - 372817920000000 * X ^ 9 + 393216000000000 * X ^ 10 + 78643200000000 * X ^ 11) * e0 T G hT hG + (1420621824 + 1767713280 * X + 74885028000 * X ^ 2 - 520005928220 * X ^ 3 - 778221273600 * X ^ 4 + 845678658240 * X ^ 5 + 1065960960000 * X ^ 6 - 804473856000 * X ^ 7 - 540672000000 * X ^ 8 + 229376000000 * X ^ 9) * e1 T G hT hG + (679680 + 21234756 * X - 100521300 * X ^ 2 - 140215200 * X ^ 3 + 155112960 * X ^ 4 + 122880000 * X ^ 5 - 36864000 * X ^ 6) * e2 T G hT hG + (708 - 2655 * X - 2400 * X ^ 2 + 640 * X ^ 3) * e3 T G hT hG
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, dOfNat, Derivation.map_natCast, Derivation.map_one_eq_zero,
    Nat.reduceSub, pow_one] at h
  have hm : (X ^ 0 * (65536 - 4822528 * X ^ 2 + 91994361 * X ^ 4 - 120563200 * X ^ 6 + 40960000 * X ^ 8)) * ((-2832000 - 3450600 * X + 9600000 * X ^ 2 + 1920000 * X ^ 3) * G + (-7788000 + 6905130 * X + 15139200 * X ^ 2 - 48840000 * X ^ 3 - 23040000 * X ^ 4 + 3072000 * X ^ 5) * derivative ℚ G + (679680 - 18777156 * X + 49523370 * X ^ 2 + 49792800 * X ^ 3 - 84960000 * X ^ 4 - 61440000 * X ^ 5 + 12288000 * X ^ 6) * derivative ℚ (derivative ℚ G) + (181248 - 679680 * X - 7283052 * X ^ 2 + 25171285 * X ^ 3 + 27136800 * X ^ 4 - 23020160 * X ^ 5 - 15360000 * X ^ 6 + 4096000 * X ^ 7) * derivative ℚ (derivative ℚ (derivative ℚ G)) - (-991200 - 1207710 * X + 3360000 * X ^ 2 + 672000 * X ^ 3)) = 0 := by
    linear_combination h
  have := (mul_eq_zero.mp hm).resolve_left nz_c
  linear_combination this

set_option maxHeartbeats 3200000 in
lemma hT3 (T G : PowerSeries ℚ) (hT : 25 * T ^ 4 - 35 * T ^ 3 + (7 + 20 * X) * T ^ 2 + (3 - 14 * X) * T - (3 * X - 4 * X ^ 2) = 0) (hG : G = T) : (489273420000 * X ^ 3 - 433778616000 * X ^ 4) * G + (1345501905000 * X ^ 3 - 1733090975400 * X ^ 4 + 4172408544000 * X ^ 5 - 2981951731200 * X ^ 6) * derivative ℚ G + (-117425620800 * X ^ 3 - 1138533195660 * X ^ 4 - 1501458939600 * X ^ 5 + 14050953096000 * X ^ 6 - 17647571788800 * X ^ 7) * derivative ℚ (derivative ℚ G) + (-31313498880 * X ^ 3 + 146016700416 * X ^ 4 - 4483262401680 * X ^ 5 + 5851459032536 * X ^ 6 + 6875390688000 * X ^ 7 - 11602288793600 * X ^ 8) * derivative ℚ (derivative ℚ (derivative ℚ G)) + (30632912640 * X ^ 4 - 61010825216 * X ^ 5 - 1127075797485 * X ^ 6 + 2244769385584 * X ^ 7 + 765822816000 * X ^ 8 - 1525270630400 * X ^ 9) * derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))) - (171245697000 * X ^ 3 - 151822515600 * X ^ 4) = 0 := by
  have h0 := hZ T G hT hG
  have hp1 : (-2832000 - 3450600 * X + 9600000 * X ^ 2 + 1920000 * X ^ 3) * G + (-7788000 + 6905130 * X + 15139200 * X ^ 2 - 48840000 * X ^ 3 - 23040000 * X ^ 4 + 3072000 * X ^ 5) * derivative ℚ G + (679680 - 18777156 * X + 49523370 * X ^ 2 + 49792800 * X ^ 3 - 84960000 * X ^ 4 - 61440000 * X ^ 5 + 12288000 * X ^ 6) * derivative ℚ (derivative ℚ G) + (181248 - 679680 * X - 7283052 * X ^ 2 + 25171285 * X ^ 3 + 27136800 * X ^ 4 - 23020160 * X ^ 5 - 15360000 * X ^ 6 + 4096000 * X ^ 7) * derivative ℚ (derivative ℚ (derivative ℚ G)) = -991200 - 1207710 * X + 3360000 * X ^ 2 + 672000 * X ^ 3 := by linear_combination h0
  have h1 := ord3_d G (-2832000 - 3450600 * X + 9600000 * X ^ 2 + 1920000 * X ^ 3) (-3450600 + 19200000 * X + 5760000 * X ^ 2) (-7788000 + 6905130 * X + 15139200 * X ^ 2 - 48840000 * X ^ 3 - 23040000 * X ^ 4 + 3072000 * X ^ 5) (6905130 + 30278400 * X - 146520000 * X ^ 2 - 92160000 * X ^ 3 + 15360000 * X ^ 4) (679680 - 18777156 * X + 49523370 * X ^ 2 + 49792800 * X ^ 3 - 84960000 * X ^ 4 - 61440000 * X ^ 5 + 12288000 * X ^ 6) (-18777156 + 99046740 * X + 149378400 * X ^ 2 - 339840000 * X ^ 3 - 307200000 * X ^ 4 + 73728000 * X ^ 5) (181248 - 679680 * X - 7283052 * X ^ 2 + 25171285 * X ^ 3 + 27136800 * X ^ 4 - 23020160 * X ^ 5 - 15360000 * X ^ 6 + 4096000 * X ^ 7) (-679680 - 14566104 * X + 75513855 * X ^ 2 + 108547200 * X ^ 3 - 115100800 * X ^ 4 - 92160000 * X ^ 5 + 28672000 * X ^ 6) (-991200 - 1207710 * X + 3360000 * X ^ 2 + 672000 * X ^ 3) (-1207710 + 6720000 * X + 2016000 * X ^ 2) dl1 dl2 dl3 dl4 dl5 hp1
  have hm : (X ^ 0 * (708 - 2655 * X - 2400 * X ^ 2 + 640 * X ^ 3)) * ((489273420000 * X ^ 3 - 433778616000 * X ^ 4) * G + (1345501905000 * X ^ 3 - 1733090975400 * X ^ 4 + 4172408544000 * X ^ 5 - 2981951731200 * X ^ 6) * derivative ℚ G + (-117425620800 * X ^ 3 - 1138533195660 * X ^ 4 - 1501458939600 * X ^ 5 + 14050953096000 * X ^ 6 - 17647571788800 * X ^ 7) * derivative ℚ (derivative ℚ G) + (-31313498880 * X ^ 3 + 146016700416 * X ^ 4 - 4483262401680 * X ^ 5 + 5851459032536 * X ^ 6 + 6875390688000 * X ^ 7 - 11602288793600 * X ^ 8) * derivative ℚ (derivative ℚ (derivative ℚ G)) + (30632912640 * X ^ 4 - 61010825216 * X ^ 5 - 1127075797485 * X ^ 6 + 2244769385584 * X ^ 7 + 765822816000 * X ^ 8 - 1525270630400 * X ^ 9) * derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))) - (171245697000 * X ^ 3 - 151822515600 * X ^ 4)) = 0 := by
    linear_combination (-122318355 * X ^ 3 + 570377736 * X ^ 4) * h0 + (119659815 * X ^ 4 - 238323536 * X ^ 5) * h1
  exact (mul_eq_zero.mp hm).resolve_left nz_g

set_option maxHeartbeats 3200000 in
lemma hTC (T G : PowerSeries ℚ) (hT : 25 * T ^ 4 - 35 * T ^ 3 + (7 + 20 * X) * T ^ 2 + (3 - 14 * X) * T - (3 * X - 4 * X ^ 2) = 0) (hG : G = T) : C (489273420000 : ℚ) * (X ^ 3 * (G)) + C (-433778616000 : ℚ) * (X ^ 4 * (G)) + C (-246424473600 : ℚ) * (X ^ 0 * (X * derivative ℚ G)) + C (775523972928 : ℚ) * (X ^ 1 * (X * derivative ℚ G)) + C (279965082210 : ℚ) * (X ^ 2 * (X * derivative ℚ G)) + C (-1997330284232 : ℚ) * (X ^ 3 * (X * derivative ℚ G)) + C (-722700072000 : ℚ) * (X ^ 4 * (X * derivative ℚ G)) + C (612666252800 : ℚ) * (X ^ 5 * (X * derivative ℚ G)) + C (430902535680 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) + C (-1226594799424 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) + C (-86579762955 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) + C (5636627204216 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ G))) + C (1848832008000 : ℚ) * (X ^ 4 * (X * derivative ℚ (X * derivative ℚ G))) + C (381317657600 : ℚ) * (X ^ 5 * (X * derivative ℚ (X * derivative ℚ G))) + C (-215110974720 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (512081651712 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (2279192383230 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (-7617157280968 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (2280453792000 : ℚ) * (X ^ 4 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (-2450665011200 : ℚ) * (X ^ 5 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (30632912640 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) + C (-61010825216 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) + C (-1127075797485 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) + C (2244769385584 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) + C (765822816000 : ℚ) * (X ^ 4 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) + C (-1525270630400 : ℚ) * (X ^ 5 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) - (C (171245697000 : ℚ) * X ^ 3 + C (-151822515600 : ℚ) * X ^ 4) = 0 := by
  have h := hT3 T G hT hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h + (430902535680 - 1226594799424 * X - 86579762955 * X ^ 2 + 5636627204216 * X ^ 3 + 1848832008000 * X ^ 4 + 381317657600 * X ^ 5) * theta2 G + (-215110974720 + 512081651712 * X + 2279192383230 * X ^ 2 - 7617157280968 * X ^ 3 + 2280453792000 * X ^ 4 - 2450665011200 * X ^ 5) * theta3 G + (30632912640 - 61010825216 * X - 1127075797485 * X ^ 2 + 2244769385584 * X ^ 3 + 765822816000 * X ^ 4 - 1525270630400 * X ^ 5) * theta4 G

set_option maxHeartbeats 3200000 in
lemma hrec (T G : PowerSeries ℚ) (hT : 25 * T ^ 4 - 35 * T ^ 3 + (7 + 20 * X) * T ^ 2 + (3 - 14 * X) * T - (3 * X - 4 * X ^ 2) = 0) (hG : G = T) (N : ℕ) : ((-246424473600) * ((N : ℚ) + 5) ^ 1 + (430902535680) * ((N : ℚ) + 5) ^ 2 + (-215110974720) * ((N : ℚ) + 5) ^ 3 + (30632912640) * ((N : ℚ) + 5) ^ 4) * coeff (N + 5) G + ((-2575211249280) * ((N : ℚ) + 5) ^ 0 + (5009001827776) * ((N : ℚ) + 5) ^ 1 + (-3128904705856) * ((N : ℚ) + 5) ^ 2 + (756124952576) * ((N : ℚ) + 5) ^ 3 + (-61010825216) * ((N : ℚ) + 5) ^ 4) * coeff (N + 4) G + ((-37173001041840) * ((N : ℚ) + 5) ^ 0 + (64043018252310) * ((N : ℚ) + 5) ^ 1 + (-40811553201975) * ((N : ℚ) + 5) ^ 2 + (11295798763110) * ((N : ℚ) + 5) ^ 3 + (-1127075797485) * ((N : ℚ) + 5) ^ 4) * coeff (N + 3) G + ((444700475929080) * ((N : ℚ) + 5) ^ 0 + (-483915433738736) * ((N : ℚ) + 5) ^ 1 + (195408589554464) * ((N : ℚ) + 5) ^ 2 + (-34554389907976) * ((N : ℚ) + 5) ^ 3 + (2244769385584) * ((N : ℚ) + 5) ^ 4) * coeff (N + 2) G + ((82139932008000) * ((N : ℚ) + 5) ^ 0 + (-102102215016000) * ((N : ℚ) + 5) ^ 1 + (48002376840000) * ((N : ℚ) + 5) ^ 2 + (-9972711264000) * ((N : ℚ) + 5) ^ 3 + (765822816000) * ((N : ℚ) + 5) ^ 4) * coeff (N + 1) G + ((-640491407424000) * ((N : ℚ) + 5) ^ 0 + (575634929036800) * ((N : ℚ) + 5) ^ 1 + (-191649301734400) * ((N : ℚ) + 5) ^ 2 + (28054747596800) * ((N : ℚ) + 5) ^ 3 + (-1525270630400) * ((N : ℚ) + 5) ^ 4) * coeff (N + 0) G = 0 := by
  have h := congrArg (coeff (N + 5)) (hTC T G hT hG)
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
  have e5_1 : coeff (N + 5) (X ^ 5 * (X * derivative ℚ G)) = ((N : ℚ) + 0) ^ 1 * coeff (N + 0) G := by
    rw [show N + 5 = N + 0 + 5 from rfl, coeff_X_pow_mul, coeff_theta]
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
  have e5_2 : coeff (N + 5) (X ^ 5 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 0) ^ 2 * coeff (N + 0) G := by
    rw [show N + 5 = N + 0 + 5 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e0_3 : coeff (N + 5) (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 5) ^ 3 * coeff (N + 5) G := by
    rw [show N + 5 = N + 5 + 0 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e1_3 : coeff (N + 5) (X ^ 1 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 4) ^ 3 * coeff (N + 4) G := by
    rw [show N + 5 = N + 4 + 1 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e2_3 : coeff (N + 5) (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 3) ^ 3 * coeff (N + 3) G := by
    rw [show N + 5 = N + 3 + 2 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e3_3 : coeff (N + 5) (X ^ 3 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 2) ^ 3 * coeff (N + 2) G := by
    rw [show N + 5 = N + 2 + 3 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e4_3 : coeff (N + 5) (X ^ 4 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 1) ^ 3 * coeff (N + 1) G := by
    rw [show N + 5 = N + 1 + 4 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e5_3 : coeff (N + 5) (X ^ 5 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 0) ^ 3 * coeff (N + 0) G := by
    rw [show N + 5 = N + 0 + 5 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e0_4 : coeff (N + 5) (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) = ((N : ℚ) + 5) ^ 4 * coeff (N + 5) G := by
    rw [show N + 5 = N + 5 + 0 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e1_4 : coeff (N + 5) (X ^ 1 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) = ((N : ℚ) + 4) ^ 4 * coeff (N + 4) G := by
    rw [show N + 5 = N + 4 + 1 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e2_4 : coeff (N + 5) (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) = ((N : ℚ) + 3) ^ 4 * coeff (N + 3) G := by
    rw [show N + 5 = N + 3 + 2 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e3_4 : coeff (N + 5) (X ^ 3 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) = ((N : ℚ) + 2) ^ 4 * coeff (N + 2) G := by
    rw [show N + 5 = N + 2 + 3 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e4_4 : coeff (N + 5) (X ^ 4 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) = ((N : ℚ) + 1) ^ 4 * coeff (N + 1) G := by
    rw [show N + 5 = N + 1 + 4 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e5_4 : coeff (N + 5) (X ^ 5 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) = ((N : ℚ) + 0) ^ 4 * coeff (N + 0) G := by
    rw [show N + 5 = N + 0 + 5 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have s3 : coeff (N + 5) (X ^ 3 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s4 : coeff (N + 5) (X ^ 4 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [map_add, map_sub, coeff_C_mul, e3_0, e4_0, e0_1, e1_1, e2_1, e3_1, e4_1, e5_1, e0_2, e1_2, e2_2, e3_2, e4_2, e5_2, e0_3, e1_3, e2_3, e3_3, e4_3, e5_3, e0_4, e1_4, e2_4, e3_4, e4_4, e5_4, s3, s4, map_zero, mul_zero, sub_zero, add_zero] at h
  linear_combination h

set_option maxHeartbeats 3200000 in
lemma aux : ∀ G : ℚ⟦X⟧, 25 * G ^ 4 - 35 * G ^ 3 + (7 + 20 * X) * G ^ 2 + (3 - 14 * X) * G - (3 * X - 4 * X ^ 2) = 0 →
    ∀ n : ℕ, 5 ≤ n →
      3840 * (n : ℚ) * (7977321 * (n : ℚ) - 32086520) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * coeff n G -
        64 * ((n : ℚ) - 1) * ((n : ℚ) - 2) * (953294144 * (n : ℚ) ^ 2 - 8954569952 * (n : ℚ) + 20118837885) * coeff (n - 1) G -
        15 * ((n : ℚ) - 2) * (75138386499 * (n : ℚ) ^ 3 - 602776477876 * (n : ℚ) ^ 2 + 1515217257713 * (n : ℚ) - 1239100034728) * coeff (n - 2) G +
        8 * (280596173198 * (n : ℚ) ^ 4 - 4319298738497 * (n : ℚ) ^ 3 + 24426073694308 * (n : ℚ) ^ 2 - 60489429217342 * (n : ℚ) + 55587559491135) * coeff (n - 3) G +
        24000 * (2 * (n : ℚ) - 9) * (15954642 * (n : ℚ) ^ 3 - 135968929 * (n : ℚ) ^ 2 + 388189337 * (n : ℚ) - 380277463) * coeff (n - 4) G -
        12800 * (29790442 * (n : ℚ) - 101087659) * ((n : ℚ) - 5) * (2 * (n : ℚ) - 9) * (2 * (n : ℚ) - 11) * coeff (n - 5) G = 0 := by
  intro G hT n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 5 := ⟨n - 5, by omega⟩
  have h := hrec G G hT rfl N
  have t1 : N + 5 - 1 = N + 4 := by omega
  have t2 : N + 5 - 2 = N + 3 := by omega
  have t3 : N + 5 - 3 = N + 2 := by omega
  have t4 : N + 5 - 4 = N + 1 := by omega
  have t5 : N + 5 - 5 = N + 0 := by omega
  simp only [t1, t2, t3, t4, t5]
  push_cast
  linear_combination h

end OMA.P392211

namespace OMA.W392211

open PowerSeries OMA.S_oeis_a392211

/-- the right-hand side of the fixed point form 3 * S = N S of the quartic -/
noncomputable def N (S : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  3 * X - 4 * X ^ 2 + 14 * X * S - (7 + 20 * X) * S ^ 2 + 35 * S ^ 3 - 25 * S ^ 4

noncomputable def Psi (S T : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  14 * X - (7 + 20 * X) * (S + T) + 35 * (S ^ 2 + S * T + T ^ 2)
    - 25 * (S ^ 3 + S ^ 2 * T + S * T ^ 2 + T ^ 3)

lemma N_sub (S T : ℚ⟦X⟧) : N S - N T = (S - T) * Psi S T := by
  unfold N Psi
  ring

lemma quartic_eq (S : ℚ⟦X⟧) : quartic S = 3 * S - N S := by
  unfold quartic N
  ring

lemma X_dvd_Psi (S T : ℚ⟦X⟧) (hS : constantCoeff S = 0) (hT : constantCoeff T = 0) :
    X ∣ Psi S T := by
  rw [X_dvd_iff]
  unfold Psi
  simp [hS, hT]

lemma c3 : (3 : ℚ⟦X⟧) * C (3⁻¹ : ℚ) = 1 := by
  rw [show (3 : ℚ⟦X⟧) = C (3 : ℚ) from (map_ofNat C 3).symm, ← map_mul]
  norm_num

noncomputable def Phi (S : ℚ⟦X⟧) : ℚ⟦X⟧ := C (3⁻¹ : ℚ) * N S

lemma three_Phi (S : ℚ⟦X⟧) : 3 * Phi S = N S := by
  unfold Phi
  rw [← mul_assoc, c3, one_mul]

lemma constPhi (S : ℚ⟦X⟧) (hS : constantCoeff S = 0) : constantCoeff (Phi S) = 0 := by
  unfold Phi N
  simp [hS]

lemma Phi_dvd (S T : ℚ⟦X⟧) (hS : constantCoeff S = 0) (hT : constantCoeff T = 0) (k : ℕ)
    (h : X ^ k ∣ S - T) : X ^ (k + 1) ∣ Phi S - Phi T := by
  have e : Phi S - Phi T = C (3⁻¹ : ℚ) * ((S - T) * Psi S T) := by
    rw [← N_sub]
    unfold Phi
    ring
  rw [e, pow_succ]
  exact Dvd.dvd.mul_left (mul_dvd_mul h (X_dvd_Psi S T hS hT)) _

/-- the iterates of the fixed point map -/
noncomputable def Sk (k : ℕ) : ℚ⟦X⟧ := Phi^[k] 0

lemma Sk_zero : Sk 0 = 0 := rfl

lemma Sk_succ (k : ℕ) : Sk (k + 1) = Phi (Sk k) := Function.iterate_succ_apply' Phi k 0

lemma Sk_const (k : ℕ) : constantCoeff (Sk k) = 0 := by
  induction k with
  | zero =>
    rw [Sk_zero]
    exact map_zero _
  | succ k ih =>
    rw [Sk_succ]
    exact constPhi _ ih

lemma Sk_step (k : ℕ) : X ^ k ∣ Sk (k + 1) - Sk k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Phi_dvd (Sk (k + 1)) (Sk k) (Sk_const _) (Sk_const _) k ih
    rw [← Sk_succ (k + 1), ← Sk_succ k] at h
    exact h

lemma Sk_le (k j : ℕ) : X ^ k ∣ Sk (k + j) - Sk k := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : X ^ k ∣ Sk (k + j + 1) - Sk (k + j) :=
      Dvd.dvd.trans (pow_dvd_pow X (Nat.le_add_right k j)) (Sk_step (k + j))
    have e : Sk (k + (j + 1)) - Sk k = (Sk (k + j + 1) - Sk (k + j)) + (Sk (k + j) - Sk k) := by
      rw [← Nat.add_assoc]
      ring
    rw [e]
    exact dvd_add h1 ih

/-- the solution of the quartic with zero constant term -/
noncomputable def Sol : ℚ⟦X⟧ := mk fun n => coeff n (Sk (n + 1))

lemma Sol_approx (k : ℕ) : X ^ k ∣ Sol - Sk k := by
  rw [X_pow_dvd_iff]
  intro m hm
  obtain ⟨j, rfl⟩ : ∃ j, k = m + 1 + j := ⟨k - (m + 1), by omega⟩
  have h := (X_pow_dvd_iff.mp (Sk_le (m + 1) j)) m (Nat.lt_succ_self m)
  rw [map_sub] at h
  rw [map_sub, Sol, coeff_mk]
  linarith

lemma Sol_const : constantCoeff Sol = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, Sol, coeff_mk, coeff_zero_eq_constantCoeff_apply]
  exact Sk_const 1

lemma Sol_fix : Phi Sol = Sol := by
  have h : ∀ k : ℕ, X ^ (k + 1) ∣ Phi Sol - Sol := by
    intro k
    have h1 := Phi_dvd Sol (Sk k) Sol_const (Sk_const k) k (Sol_approx k)
    have h2 := Sol_approx (k + 1)
    rw [Sk_succ] at h2
    have e : Phi Sol - Sol = (Phi Sol - Phi (Sk k)) - (Sol - Phi (Sk k)) := by ring
    rw [e]
    exact dvd_sub h1 h2
  ext n
  have h' := (X_pow_dvd_iff.mp (h n)) n (Nat.lt_succ_self n)
  rw [map_sub] at h'
  linarith

lemma Sol_quartic : quartic Sol = 0 := by
  rw [quartic_eq, ← three_Phi, Sol_fix]
  ring

lemma uniq (S T : ℚ⟦X⟧) (hS : constantCoeff S = 0) (hT : constantCoeff T = 0)
    (qS : quartic S = 0) (qT : quartic T = 0) : T = S := by
  have h : (S - T) * (3 - Psi S T) = 0 := by
    have e := N_sub S T
    rw [quartic_eq] at qS qT
    linear_combination qS - qT + e
  have hne : (3 - Psi S T) ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := X_dvd_Psi S T hS hT
    have h1 := congrArg constantCoeff h0
    rw [hc, map_sub, map_mul, constantCoeff_X, zero_mul, sub_zero, map_ofNat] at h1
    norm_num at h1
  rcases mul_eq_zero.mp h with h1 | h1
  · exact (sub_eq_zero.mp h1).symm
  · exact absurd h1 hne

lemma ne81 : (81 : ℚ⟦X⟧) ≠ 0 := by
  intro h
  have h1 := congrArg constantCoeff h
  rw [map_ofNat, map_zero] at h1
  norm_num at h1

lemma ne9 : (9 : ℚ⟦X⟧) ≠ 0 := by
  intro h
  have h1 := congrArg constantCoeff h
  rw [map_ofNat, map_zero] at h1
  norm_num at h1

/-- the quartic with X replaced by -X -/
noncomputable def qneg (T : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  25 * T ^ 4 - 35 * T ^ 3 + (7 - 20 * X) * T ^ 2 + (3 + 14 * X) * T + (3 * X + 4 * X ^ 2)

lemma rescale_quartic (T : ℚ⟦X⟧) : rescale (-1 : ℚ) (qneg T) = quartic (rescale (-1 : ℚ) T) := by
  unfold qneg quartic
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, rescale_X, map_neg, map_one]
  ring

lemma neg_branch (S : ℚ⟦X⟧) (hS : constantCoeff S = 0) (qS : quartic S = 0) :
    3 * rescale (-1 : ℚ) S = 10 * S ^ 2 - 7 * S + 4 * X := by
  set T := C (3⁻¹ : ℚ) * (10 * S ^ 2 - 7 * S + 4 * X) with hT
  have h3 : 3 * T = 10 * S ^ 2 - 7 * S + 4 * X := by
    rw [hT, ← mul_assoc, c3, one_mul]
  have hT0 : constantCoeff T = 0 := by
    rw [hT]
    simp [hS]
  have hG : 25 * (3 * T) ^ 4 - 105 * (3 * T) ^ 3 + 9 * (7 - 20 * X) * (3 * T) ^ 2
      + 27 * (3 + 14 * X) * (3 * T) + 81 * (3 * X + 4 * X ^ 2) = 0 := by
    rw [h3]
    unfold quartic at qS
    linear_combination (10000 * S ^ 4 - 14000 * S ^ 3 + 8000 * S ^ 2 * X + 2800 * S ^ 2 - 5600 * S * X
      + 1740 * S + 1600 * X ^ 2 - 1200 * X - 189) * qS
  have h81 : (81 : ℚ⟦X⟧) * qneg T = 0 := by
    unfold qneg
    linear_combination hG
  have hq : qneg T = 0 := (mul_eq_zero.mp h81).resolve_left ne81
  have hq' : quartic (rescale (-1 : ℚ) T) = 0 := by
    rw [← rescale_quartic, hq, map_zero]
  have hc' : constantCoeff (rescale (-1 : ℚ) T) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply, hT0]
    simp
  have hu := uniq S (rescale (-1 : ℚ) T) hS hc' qS hq'
  have hr : rescale (-1 : ℚ) S = T := by
    rw [← hu, rescale_rescale]
    norm_num
  rw [hr, h3]

lemma R_id (S : ℚ⟦X⟧) (hS : constantCoeff S = 0) (qS : quartic S = 0) :
    (1 - 2 * S) ^ 2 = 1 + 4 * rescale (-1 : ℚ) S - 4 * (rescale (-1 : ℚ) S) ^ 2 := by
  have h3 := neg_branch S hS qS
  have h : 9 * (1 - 2 * S) ^ 2 - 9 - 12 * (3 * rescale (-1 : ℚ) S)
      + 4 * (3 * rescale (-1 : ℚ) S) ^ 2 = 0 := by
    rw [h3]
    unfold quartic at qS
    linear_combination 16 * qS
  have h9 : (9 : ℚ⟦X⟧) * ((1 - 2 * S) ^ 2
      - (1 + 4 * rescale (-1 : ℚ) S - 4 * (rescale (-1 : ℚ) S) ^ 2)) = 0 := by
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h9).resolve_left ne9)

end OMA.W392211

theorem OMA.solution : type_of% @OMA.S_oeis_a392211.main := by
  refine ⟨OMA.W392211.Sol, OMA.W392211.Sol_const, OMA.W392211.Sol_quartic,
    fun T hT qT => OMA.W392211.uniq _ T OMA.W392211.Sol_const hT OMA.W392211.Sol_quartic qT,
    ⟨1 - 2 * OMA.W392211.Sol, ?_, OMA.W392211.R_id _ OMA.W392211.Sol_const OMA.W392211.Sol_quartic, by ring⟩, ?_⟩
  · rw [map_sub, map_mul, OMA.W392211.Sol_const, mul_zero, sub_zero, map_one]
  · intro n hn
    have q := OMA.W392211.Sol_quartic
    unfold OMA.S_oeis_a392211.quartic at q
    have h := OMA.P392211.aux OMA.W392211.Sol q n hn
    unfold OMA.S_oeis_a392211.recurrenceAt OMA.S_oeis_a392211.p0 OMA.S_oeis_a392211.p1
      OMA.S_oeis_a392211.p2 OMA.S_oeis_a392211.p3 OMA.S_oeis_a392211.p4 OMA.S_oeis_a392211.p5
    linear_combination h
