import OMAStatements.S_oeis_a107026
import Mathlib

namespace OMA.PA

open PowerSeries

set_option maxHeartbeats 1600000 in
lemma dOfNat (m : ℕ) [m.AtLeastTwo] : derivative ℚ (ofNat(m) : PowerSeries ℚ) = 0 := by
  rw [← Nat.cast_ofNat (R := PowerSeries ℚ)]
  exact Derivation.map_natCast _ _

set_option maxHeartbeats 1600000 in
lemma modk_d (B1 B2 B3 Q K a b c d a' b' c' d' m10 m11 m12 m13 m20 m21 m22 m23 m30 m31 m32 m33 : PowerSeries ℚ)
    (ha : derivative ℚ a = a') (hb : derivative ℚ b = b') (hc : derivative ℚ c = c') (hd : derivative ℚ d = d')
    (h1 : K * derivative ℚ B1 = m10 + m11 * B1 + m12 * B2 + m13 * B3) (h2 : K * derivative ℚ B2 = m20 + m21 * B1 + m22 * B2 + m23 * B3) (h3 : K * derivative ℚ B3 = m30 + m31 * B1 + m32 * B2 + m33 * B3)
    (e : Q = a + b * B1 + c * B2 + d * B3) :
    K * derivative ℚ Q = (a' * K + b * m10 + c * m20 + d * m30) + (b' * K + b * m11 + c * m21 + d * m31) * B1 + (c' * K + b * m12 + c * m22 + d * m32) * B2 + (d' * K + b * m13 + c * m23 + d * m33) * B3 := by
  have h := congrArg (derivative ℚ) e
  simp only [map_add, Derivation.leibniz, smul_eq_mul] at h
  rw [ha, hb, hc, hd] at h
  linear_combination K * h + b * h1 + c * h2 + d * h3

set_option maxHeartbeats 1600000 in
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

set_option maxHeartbeats 1600000 in
lemma coeff_theta (F : PowerSeries ℚ) (k : ℕ) : coeff k (X * derivative ℚ F) = (k : ℚ) * coeff k F := by
  rcases k with _ | k
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

set_option maxHeartbeats 1600000 in
lemma theta2 (G : PowerSeries ℚ) : X * derivative ℚ (X * derivative ℚ G)
    = X * derivative ℚ G + X ^ 2 * derivative ℚ (derivative ℚ G) := by
  rw [Derivation.leibniz, derivative_X]
  simp only [smul_eq_mul]
  ring

set_option maxHeartbeats 1600000 in
lemma theta3 (G : PowerSeries ℚ) : X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))
    = X * derivative ℚ G + 3 * X ^ 2 * derivative ℚ (derivative ℚ G)
      + X ^ 3 * derivative ℚ (derivative ℚ (derivative ℚ G)) := by
  rw [theta2]
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul, nsmul_eq_mul,
    Derivation.map_one_eq_zero, mul_zero, add_zero]
  push_cast
  ring

set_option maxHeartbeats 1600000 in
lemma theta4 (G : PowerSeries ℚ) : X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))
    = X * derivative ℚ G + 7 * X ^ 2 * derivative ℚ (derivative ℚ G)
      + 6 * X ^ 3 * derivative ℚ (derivative ℚ (derivative ℚ G))
      + X ^ 4 * derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))) := by
  rw [theta3]
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul, nsmul_eq_mul,
    Derivation.map_one_eq_zero, mul_zero, add_zero, dOfNat, zero_mul, map_zero]
  push_cast
  ring

set_option maxHeartbeats 1600000 in
lemma dl0 : derivative ℚ (54 * X - 1376 * X ^ 2 + 8192 * X ^ 3 : PowerSeries ℚ) = 54 - 2752 * X + 24576 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl1 : derivative ℚ (0 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl2 : derivative ℚ (1 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl3 : derivative ℚ (3 - 48 * X : PowerSeries ℚ) = -48 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl4 : derivative ℚ (-6 + 224 * X - 2048 * X ^ 2 : PowerSeries ℚ) = 224 - 4096 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl5 : derivative ℚ (-3 + 112 * X - 1024 * X ^ 2 : PowerSeries ℚ) = 112 - 2048 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl6 : derivative ℚ (6 - 192 * X + 1536 * X ^ 2 : PowerSeries ℚ) = -192 + 3072 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl7 : derivative ℚ (-324 + 10080 * X - 90624 * X ^ 2 + 196608 * X ^ 3 : PowerSeries ℚ) = 10080 - 181248 * X + 589824 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl8 : derivative ℚ (-486 + 28608 * X - 668160 * X ^ 2 + 7192576 * X ^ 3 - 29360128 * X ^ 4 : PowerSeries ℚ) = 28608 - 1336320 * X + 21577728 * X ^ 2 - 117440512 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl9 : derivative ℚ (324 - 10944 * X + 54784 * X ^ 2 + 1253376 * X ^ 3 - 10485760 * X ^ 4 : PowerSeries ℚ) = -10944 + 109568 * X + 3760128 * X ^ 2 - 41943040 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl10 : derivative ℚ (486 - 25152 * X + 488960 * X ^ 2 - 4292608 * X ^ 3 + 14680064 * X ^ 4 : PowerSeries ℚ) = -25152 + 977920 * X - 12877824 * X ^ 2 + 58720256 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma nz_fu : (1 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

set_option maxHeartbeats 1600000 in
lemma nz_f : (X ^ 0 * (1) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_fu

set_option maxHeartbeats 1600000 in
lemma nz_wu : (16 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

set_option maxHeartbeats 1600000 in
lemma nz_w : (X ^ 0 * (16) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_wu

set_option maxHeartbeats 1600000 in
lemma nz_cu : (5832 - 297216 * X + 5556224 * X ^ 2 - 45088768 * X ^ 3 + 134217728 * X ^ 4 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

set_option maxHeartbeats 1600000 in
lemma nz_c : (X ^ 1 * (5832 - 297216 * X + 5556224 * X ^ 2 - 45088768 * X ^ 3 + 134217728 * X ^ 4) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_cu

set_option maxHeartbeats 1600000 in
lemma nz_gu : (1 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

set_option maxHeartbeats 1600000 in
lemma nz_g : (X ^ 0 * (1) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_gu

set_option maxHeartbeats 1600000 in
lemma nz_2u : (1 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

set_option maxHeartbeats 1600000 in
lemma nz_2 : (X ^ 0 * (1) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_2u

set_option maxHeartbeats 1600000 in
lemma nz_3u : (1 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

set_option maxHeartbeats 1600000 in
lemma nz_3 : (X ^ 0 * (1) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_3u

set_option maxHeartbeats 1600000 in
lemma hB1 (T G : PowerSeries ℚ) (hT : (2 * T) ^ 4 * X - (T + 1) ^ 3 * (T - 1) = 0) (hG : G = T) : (54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * derivative ℚ T = (3 - 48 * X) + (-6 + 224 * X - 2048 * X ^ 2) * T + (-3 + 112 * X - 1024 * X ^ 2) * T ^ 2 + (6 - 192 * X + 1536 * X ^ 2) * T ^ 3 := by
  have h := congrArg (derivative ℚ) hT
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, dOfNat, Derivation.map_natCast, Derivation.map_one_eq_zero,
    Nat.reduceSub, pow_one] at h
  have hm : (X ^ 0 * (16)) * ((54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * derivative ℚ T - ((3 - 48 * X) + (-6 + 224 * X - 2048 * X ^ 2) * T + (-3 + 112 * X - 1024 * X ^ 2) * T ^ 2 + (6 - 192 * X + 1536 * X ^ 2) * T ^ 3)) = 0 := by
    linear_combination (-39 - 30 * T + 39 * T ^ 2 + 30 * T ^ 3 + 992 * X + 544 * X * T - 672 * X * T ^ 2 - 1248 * X * T ^ 3 - 5888 * X ^ 2 + 1024 * X ^ 2 * T - 2304 * X ^ 2 * T ^ 2 + 16896 * X ^ 2 * T ^ 3 - 32768 * X ^ 3 * T + 49152 * X ^ 3 * T ^ 2 - 73728 * X ^ 3 * T ^ 3) * h + (-48 + 78 * derivative ℚ T + 192 * T - 96 * T * derivative ℚ T - 336 * T ^ 2 - 120 * T ^ 2 * derivative ℚ T + 480 * T ^ 3 + 768 * X - 1120 * X * derivative ℚ T - 5120 * X * T + 1152 * X * T * derivative ℚ T + 8448 * X * T ^ 2 + 4992 * X * T ^ 2 * derivative ℚ T - 12288 * X * T ^ 3 - 10240 * X ^ 2 * derivative ℚ T + 32768 * X ^ 2 * T + 18432 * X ^ 2 * T * derivative ℚ T - 49152 * X ^ 2 * T ^ 2 - 67584 * X ^ 2 * T ^ 2 * derivative ℚ T + 73728 * X ^ 2 * T ^ 3 + 131072 * X ^ 3 * derivative ℚ T - 196608 * X ^ 3 * T * derivative ℚ T + 294912 * X ^ 3 * T ^ 2 * derivative ℚ T) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_w
  linear_combination this

set_option maxHeartbeats 1600000 in
lemma hB2 (T G : PowerSeries ℚ) (hT : (2 * T) ^ 4 * X - (T + 1) ^ 3 * (T - 1) = 0) (hG : G = T) : (54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * derivative ℚ (T ^ 2) = (12 - 192 * X) + (30 - 480 * X) * T + (-12 + 448 * X - 4096 * X ^ 2) * T ^ 2 + (-30 + 608 * X - 2048 * X ^ 2) * T ^ 3 := by
  have hd : derivative ℚ (T ^ 2) = 2 * T ^ 1 * derivative ℚ T := by
    rw [Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.reduceSub, pow_one]
    try push_cast
    try ring
  rw [hd]
  have hm : (X ^ 0 * (1)) * ((54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * (2 * T ^ 1 * derivative ℚ T) - ((12 - 192 * X) + (30 - 480 * X) * T + (-12 + 448 * X - 4096 * X ^ 2) * T ^ 2 + (-30 + 608 * X - 2048 * X ^ 2) * T ^ 3)) = 0 := by
    linear_combination (2 * T) * hB1 T G hT hG + (-12 + 192 * X) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_2
  linear_combination this

set_option maxHeartbeats 1600000 in
lemma hB3 (T G : PowerSeries ℚ) (hT : (2 * T) ^ 4 * X - (T + 1) ^ 3 * (T - 1) = 0) (hG : G = T) : (54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * derivative ℚ (T ^ 3) = (-45 + 192 * X) + (-72 + 96 * X) * T + (45 - 720 * X) * T ^ 2 + (72 + 288 * X - 6144 * X ^ 2) * T ^ 3 := by
  have hd : derivative ℚ (T ^ 3) = 3 * T ^ 2 * derivative ℚ T := by
    rw [Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.reduceSub, pow_one]
    try push_cast
    try ring
  rw [hd]
  have hm : (X ^ 0 * (1)) * ((54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * (3 * T ^ 2 * derivative ℚ T) - ((-45 + 192 * X) + (-72 + 96 * X) * T + (45 - 720 * X) * T ^ 2 + (72 + 288 * X - 6144 * X ^ 2) * T ^ 3)) = 0 := by
    linear_combination (3 * T ^ 2) * hB1 T G hT hG + (45 - 18 * T - 192 * X + 288 * X * T) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_3
  linear_combination this

set_option maxHeartbeats 1600000 in
lemma e0 (T G : PowerSeries ℚ) (hT : (2 * T) ^ 4 * X - (T + 1) ^ 3 * (T - 1) = 0) (hG : G = T) : ((1) * G) = (0) + (1) * T + (0) * T ^ 2 + (0) * T ^ 3 := by
  have hm : (X ^ 0 * (1)) * (((1) * G) - ((0) + (1) * T + (0) * T ^ 2 + (0) * T ^ 3)) = 0 := by
    linear_combination (1) * hG + (0) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_f
  linear_combination this

set_option maxHeartbeats 1600000 in
lemma e1 (T G : PowerSeries ℚ) (hT : (2 * T) ^ 4 * X - (T + 1) ^ 3 * (T - 1) = 0) (hG : G = T) : ((54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * derivative ℚ ((1) * G)) = (3 - 48 * X) + (-6 + 224 * X - 2048 * X ^ 2) * T + (-3 + 112 * X - 1024 * X ^ 2) * T ^ 2 + (6 - 192 * X + 1536 * X ^ 2) * T ^ 3 := by
  have h := modk_d T (T ^ 2) (T ^ 3) ((1) * G) (54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) (0) (1) (0) (0) (0) (0) (0) (0) (3 - 48 * X) (-6 + 224 * X - 2048 * X ^ 2) (-3 + 112 * X - 1024 * X ^ 2) (6 - 192 * X + 1536 * X ^ 2) (12 - 192 * X) (30 - 480 * X) (-12 + 448 * X - 4096 * X ^ 2) (-30 + 608 * X - 2048 * X ^ 2) (-45 + 192 * X) (-72 + 96 * X) (45 - 720 * X) (72 + 288 * X - 6144 * X ^ 2)
    dl1 dl2 dl1 dl1 (hB1 T G hT hG) (hB2 T G hT hG) (hB3 T G hT hG) (e0 T G hT hG)
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma e2 (T G : PowerSeries ℚ) (hT : (2 * T) ^ 4 * X - (T + 1) ^ 3 * (T - 1) = 0) (hG : G = T) : ((54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * derivative ℚ ((54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * derivative ℚ ((1) * G))) = (-324 + 10080 * X - 90624 * X ^ 2 + 196608 * X ^ 3) + (-486 + 28608 * X - 668160 * X ^ 2 + 7192576 * X ^ 3 - 29360128 * X ^ 4) * T + (324 - 10944 * X + 54784 * X ^ 2 + 1253376 * X ^ 3 - 10485760 * X ^ 4) * T ^ 2 + (486 - 25152 * X + 488960 * X ^ 2 - 4292608 * X ^ 3 + 14680064 * X ^ 4) * T ^ 3 := by
  have h := modk_d T (T ^ 2) (T ^ 3) ((54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * derivative ℚ ((1) * G)) (54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) (3 - 48 * X) (-6 + 224 * X - 2048 * X ^ 2) (-3 + 112 * X - 1024 * X ^ 2) (6 - 192 * X + 1536 * X ^ 2) (-48) (224 - 4096 * X) (112 - 2048 * X) (-192 + 3072 * X) (3 - 48 * X) (-6 + 224 * X - 2048 * X ^ 2) (-3 + 112 * X - 1024 * X ^ 2) (6 - 192 * X + 1536 * X ^ 2) (12 - 192 * X) (30 - 480 * X) (-12 + 448 * X - 4096 * X ^ 2) (-30 + 608 * X - 2048 * X ^ 2) (-45 + 192 * X) (-72 + 96 * X) (45 - 720 * X) (72 + 288 * X - 6144 * X ^ 2)
    dl3 dl4 dl5 dl6 (hB1 T G hT hG) (hB2 T G hT hG) (hB3 T G hT hG) (e1 T G hT hG)
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma e3 (T G : PowerSeries ℚ) (hT : (2 * T) ^ 4 * X - (T + 1) ^ 3 * (T - 1) = 0) (hG : G = T) : ((54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * derivative ℚ ((54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * derivative ℚ ((54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * derivative ℚ ((1) * G)))) = (-19440 + 1685088 * X - 51108864 * X ^ 2 + 709042176 * X ^ 3 - 4580966400 * X ^ 4 + 11072962560 * X ^ 5) + (-22356 + 2638080 * X - 130836480 * X ^ 2 + 3354230784 * X ^ 3 - 46209433600 * X ^ 4 + 323498278912 * X ^ 5 - 901943132160 * X ^ 6) * T + (19440 - 1936512 * X + 59907072 * X ^ 2 - 653967360 * X ^ 3 - 749207552 * X ^ 4 + 57461964800 * X ^ 5 - 270582939648 * X ^ 6) * T ^ 2 + (22356 - 2238912 * X + 93182976 * X ^ 2 - 2027274240 * X ^ 3 + 24099422208 * X ^ 4 - 147949879296 * X ^ 5 + 367219703808 * X ^ 6) * T ^ 3 := by
  have h := modk_d T (T ^ 2) (T ^ 3) ((54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * derivative ℚ ((54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * derivative ℚ ((1) * G))) (54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) (-324 + 10080 * X - 90624 * X ^ 2 + 196608 * X ^ 3) (-486 + 28608 * X - 668160 * X ^ 2 + 7192576 * X ^ 3 - 29360128 * X ^ 4) (324 - 10944 * X + 54784 * X ^ 2 + 1253376 * X ^ 3 - 10485760 * X ^ 4) (486 - 25152 * X + 488960 * X ^ 2 - 4292608 * X ^ 3 + 14680064 * X ^ 4) (10080 - 181248 * X + 589824 * X ^ 2) (28608 - 1336320 * X + 21577728 * X ^ 2 - 117440512 * X ^ 3) (-10944 + 109568 * X + 3760128 * X ^ 2 - 41943040 * X ^ 3) (-25152 + 977920 * X - 12877824 * X ^ 2 + 58720256 * X ^ 3) (3 - 48 * X) (-6 + 224 * X - 2048 * X ^ 2) (-3 + 112 * X - 1024 * X ^ 2) (6 - 192 * X + 1536 * X ^ 2) (12 - 192 * X) (30 - 480 * X) (-12 + 448 * X - 4096 * X ^ 2) (-30 + 608 * X - 2048 * X ^ 2) (-45 + 192 * X) (-72 + 96 * X) (45 - 720 * X) (72 + 288 * X - 6144 * X ^ 2)
    dl7 dl8 dl9 dl10 (hB1 T G hT hG) (hB2 T G hT hG) (hB3 T G hT hG) (e2 T G hT hG)
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma hZ (T G : PowerSeries ℚ) (hT : (2 * T) ^ 4 * X - (T + 1) ^ 3 * (T - 1) = 0) (hG : G = T) : (2520 - 136320 * X + 1118208 * X ^ 2 + 196608 * X ^ 3) * G + (-378 + 122256 * X - 2913024 * X ^ 2 + 23470080 * X ^ 3 + 6684672 * X ^ 4) * derivative ℚ G + (-3402 * X + 223632 * X ^ 2 - 4405248 * X ^ 3 + 25092096 * X ^ 4 + 9437184 * X ^ 5) * derivative ℚ (derivative ℚ G) + (-1701 * X ^ 2 + 74448 * X ^ 3 - 1036800 * X ^ 4 + 4366336 * X ^ 5 + 2097152 * X ^ 6) * derivative ℚ (derivative ℚ (derivative ℚ G)) = 1764 + 37632 * X - 6144 * X ^ 2 := by
  have h : (14696640 * X - 1544002560 * X ^ 2 + 61039558656 * X ^ 3 - 1202250842112 * X ^ 4 + 12639308611584 * X ^ 5 - 67622783680512 * X ^ 6 + 141218524692480 * X ^ 7 + 26388279066624 * X ^ 8) * ((1) * G) + (-40824 + 6172416 * X - 176910336 * X ^ 2 + 1884831744 * X ^ 3 - 9308209152 * X ^ 4 + 20124270592 * X ^ 5 + 57982058496 * X ^ 6) * ((54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * derivative ℚ ((1) * G)) + (3402 - 259488 * X + 5262336 * X ^ 2 - 30523392 * X ^ 3 - 18874368 * X ^ 4) * ((54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * derivative ℚ ((54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * derivative ℚ ((1) * G))) + (-63 + 1152 * X + 512 * X ^ 2) * ((54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * derivative ℚ ((54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * derivative ℚ ((54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * derivative ℚ ((1) * G)))) = 10287648 * X - 304819200 * X ^ 2 - 1419485184 * X ^ 3 + 131381329920 * X ^ 4 - 1494157885440 * X ^ 5 + 5327906930688 * X ^ 6 - 824633720832 * X ^ 7 := by
    linear_combination (14696640 * X - 1544002560 * X ^ 2 + 61039558656 * X ^ 3 - 1202250842112 * X ^ 4 + 12639308611584 * X ^ 5 - 67622783680512 * X ^ 6 + 141218524692480 * X ^ 7 + 26388279066624 * X ^ 8) * e0 T G hT hG + (-40824 + 6172416 * X - 176910336 * X ^ 2 + 1884831744 * X ^ 3 - 9308209152 * X ^ 4 + 20124270592 * X ^ 5 + 57982058496 * X ^ 6) * e1 T G hT hG + (3402 - 259488 * X + 5262336 * X ^ 2 - 30523392 * X ^ 3 - 18874368 * X ^ 4) * e2 T G hT hG + (-63 + 1152 * X + 512 * X ^ 2) * e3 T G hT hG
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, dOfNat, Derivation.map_natCast, Derivation.map_one_eq_zero,
    Nat.reduceSub, pow_one] at h
  have hm : (X ^ 1 * (5832 - 297216 * X + 5556224 * X ^ 2 - 45088768 * X ^ 3 + 134217728 * X ^ 4)) * ((2520 - 136320 * X + 1118208 * X ^ 2 + 196608 * X ^ 3) * G + (-378 + 122256 * X - 2913024 * X ^ 2 + 23470080 * X ^ 3 + 6684672 * X ^ 4) * derivative ℚ G + (-3402 * X + 223632 * X ^ 2 - 4405248 * X ^ 3 + 25092096 * X ^ 4 + 9437184 * X ^ 5) * derivative ℚ (derivative ℚ G) + (-1701 * X ^ 2 + 74448 * X ^ 3 - 1036800 * X ^ 4 + 4366336 * X ^ 5 + 2097152 * X ^ 6) * derivative ℚ (derivative ℚ (derivative ℚ G)) - (1764 + 37632 * X - 6144 * X ^ 2)) = 0 := by
    linear_combination h
  have := (mul_eq_zero.mp hm).resolve_left nz_c
  linear_combination this

set_option maxHeartbeats 1600000 in
lemma hT3 (T G : PowerSeries ℚ) (hT : (2 * T) ^ 4 * X - (T + 1) ^ 3 * (T - 1) = 0) (hG : G = T) : (-2520 * X + 136320 * X ^ 2 - 1118208 * X ^ 3 - 196608 * X ^ 4) * G + (378 * X - 122256 * X ^ 2 + 2913024 * X ^ 3 - 23470080 * X ^ 4 - 6684672 * X ^ 5) * derivative ℚ G + (3402 * X ^ 2 - 223632 * X ^ 3 + 4405248 * X ^ 4 - 25092096 * X ^ 5 - 9437184 * X ^ 6) * derivative ℚ (derivative ℚ G) + (1701 * X ^ 3 - 74448 * X ^ 4 + 1036800 * X ^ 5 - 4366336 * X ^ 6 - 2097152 * X ^ 7) * derivative ℚ (derivative ℚ (derivative ℚ G)) - (-1764 * X - 37632 * X ^ 2 + 6144 * X ^ 3) = 0 := by
  have h0 := hZ T G hT hG
  have hm : (X ^ 0 * (1)) * ((-2520 * X + 136320 * X ^ 2 - 1118208 * X ^ 3 - 196608 * X ^ 4) * G + (378 * X - 122256 * X ^ 2 + 2913024 * X ^ 3 - 23470080 * X ^ 4 - 6684672 * X ^ 5) * derivative ℚ G + (3402 * X ^ 2 - 223632 * X ^ 3 + 4405248 * X ^ 4 - 25092096 * X ^ 5 - 9437184 * X ^ 6) * derivative ℚ (derivative ℚ G) + (1701 * X ^ 3 - 74448 * X ^ 4 + 1036800 * X ^ 5 - 4366336 * X ^ 6 - 2097152 * X ^ 7) * derivative ℚ (derivative ℚ (derivative ℚ G)) - (-1764 * X - 37632 * X ^ 2 + 6144 * X ^ 3)) = 0 := by
    linear_combination (-X) * h0
  exact (mul_eq_zero.mp hm).resolve_left nz_g

set_option maxHeartbeats 1600000 in
lemma hTC (T G : PowerSeries ℚ) (hT : (2 * T) ^ 4 * X - (T + 1) ^ 3 * (T - 1) = 0) (hG : G = T) : C (-2520 : ℚ) * (X ^ 1 * (G)) + C (136320 : ℚ) * (X ^ 2 * (G)) + C (-1118208 : ℚ) * (X ^ 3 * (G)) + C (-196608 : ℚ) * (X ^ 4 * (G)) + C (378 : ℚ) * (X ^ 0 * (X * derivative ℚ G)) + C (-47520 : ℚ) * (X ^ 1 * (X * derivative ℚ G)) + C (581376 : ℚ) * (X ^ 2 * (X * derivative ℚ G)) + C (-7110656 : ℚ) * (X ^ 3 * (X * derivative ℚ G)) + C (-1441792 : ℚ) * (X ^ 4 * (X * derivative ℚ G)) + C (-1701 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) + C (-288 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) + C (1294848 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) + C (-11993088 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ G))) + C (-3145728 : ℚ) * (X ^ 4 * (X * derivative ℚ (X * derivative ℚ G))) + C (1701 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (-74448 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (1036800 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (-4366336 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (-2097152 : ℚ) * (X ^ 4 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) - (C (-1764 : ℚ) * X ^ 1 + C (-37632 : ℚ) * X ^ 2 + C (6144 : ℚ) * X ^ 3) = 0 := by
  have h := hT3 T G hT hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h + (-1701 - 288 * X + 1294848 * X ^ 2 - 11993088 * X ^ 3 - 3145728 * X ^ 4) * theta2 G + (1701 - 74448 * X + 1036800 * X ^ 2 - 4366336 * X ^ 3 - 2097152 * X ^ 4) * theta3 G

set_option maxHeartbeats 1600000 in
lemma hrec (T G : PowerSeries ℚ) (hT : (2 * T) ^ 4 * X - (T + 1) ^ 3 * (T - 1) = 0) (hG : G = T) (N : ℕ) : ((378) * ((N : ℚ) + 4) ^ 1 + (-1701) * ((N : ℚ) + 4) ^ 2 + (1701) * ((N : ℚ) + 4) ^ 3) * coeff (N + 4) G + ((119160) * ((N : ℚ) + 4) ^ 0 + (-270288) * ((N : ℚ) + 4) ^ 1 + (223056) * ((N : ℚ) + 4) ^ 2 + (-74448) * ((N : ℚ) + 4) ^ 3) * coeff (N + 3) G + ((-4141440) * ((N : ℚ) + 4) ^ 0 + (7843584) * ((N : ℚ) + 4) ^ 1 + (-4925952) * ((N : ℚ) + 4) ^ 2 + (1036800) * ((N : ℚ) + 4) ^ 3) * coeff (N + 2) G + ((30167040) * ((N : ℚ) + 4) ^ 0 + (-53043200) * ((N : ℚ) + 4) ^ 1 + (27303936) * ((N : ℚ) + 4) ^ 2 + (-4366336) * ((N : ℚ) + 4) ^ 3) * coeff (N + 1) G + ((89456640) * ((N : ℚ) + 4) ^ 0 + (-76939264) * ((N : ℚ) + 4) ^ 1 + (22020096) * ((N : ℚ) + 4) ^ 2 + (-2097152) * ((N : ℚ) + 4) ^ 3) * coeff (N + 0) G = 0 := by
  have h := congrArg (coeff (N + 4)) (hTC T G hT hG)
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
  have e3_3 : coeff (N + 4) (X ^ 3 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 1) ^ 3 * coeff (N + 1) G := by
    rw [show N + 4 = N + 1 + 3 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e4_3 : coeff (N + 4) (X ^ 4 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 0) ^ 3 * coeff (N + 0) G := by
    rw [show N + 4 = N + 0 + 4 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have s1 : coeff (N + 4) (X ^ 1 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s2 : coeff (N + 4) (X ^ 2 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s3 : coeff (N + 4) (X ^ 3 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [map_add, map_sub, coeff_C_mul, e1_0, e2_0, e3_0, e4_0, e0_1, e1_1, e2_1, e3_1, e4_1, e0_2, e1_2, e2_2, e3_2, e4_2, e0_3, e1_3, e2_3, e3_3, e4_3, s1, s2, s3, map_zero, mul_zero, sub_zero, add_zero] at h
  linear_combination h


open OMA.S_oeis_a107026 in
lemma sol : ∀ G : ℚ⟦X⟧, coeff 0 G = 1 →
    (2 * G) ^ 4 * X - (G + 1) ^ 3 * (G - 1) = 0 →
    ∀ n : ℕ, 4 ≤ n →
      189 * (n : ℚ) * (3 * (n : ℚ) - 1) * (3 * (n : ℚ) - 2) * coeff n G
        + 72 * (-1034 * (n : ℚ) ^ 3 + 3098 * (n : ℚ) ^ 2 - 3754 * (n : ℚ) + 1655) * coeff (n - 1) G
        + 384 * (2700 * (n : ℚ) ^ 3 - 12828 * (n : ℚ) ^ 2 + 20426 * (n : ℚ) - 10785) * coeff (n - 2) G
        + 4096 * (-1066 * (n : ℚ) ^ 3 + 6666 * (n : ℚ) ^ 2 - 12950 * (n : ℚ) + 7365) * coeff (n - 3) G
        - 65536 * (4 * (n : ℚ) - 15) * (2 * (n : ℚ) - 7) * (4 * (n : ℚ) - 13) * coeff (n - 4) G = 0 := by
  intro G _ hT n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 4 := ⟨n - 4, by omega⟩
  have h := OMA.PA.hrec G G hT rfl N
  have t1 : N + 4 - 1 = N + 3 := by omega
  have t2 : N + 4 - 2 = N + 2 := by omega
  have t3 : N + 4 - 3 = N + 1 := by omega
  have t4 : N + 4 - 4 = N + 0 := by omega
  simp only [t1, t2, t3, t4]
  push_cast
  linear_combination h

end OMA.PA

namespace OMA.PB

open PowerSeries

set_option maxHeartbeats 1600000 in
lemma dOfNat (m : ℕ) [m.AtLeastTwo] : derivative ℚ (ofNat(m) : PowerSeries ℚ) = 0 := by
  rw [← Nat.cast_ofNat (R := PowerSeries ℚ)]
  exact Derivation.map_natCast _ _

set_option maxHeartbeats 1600000 in
lemma modk_d (B1 B2 B3 Q K a b c d a' b' c' d' m10 m11 m12 m13 m20 m21 m22 m23 m30 m31 m32 m33 : PowerSeries ℚ)
    (ha : derivative ℚ a = a') (hb : derivative ℚ b = b') (hc : derivative ℚ c = c') (hd : derivative ℚ d = d')
    (h1 : K * derivative ℚ B1 = m10 + m11 * B1 + m12 * B2 + m13 * B3) (h2 : K * derivative ℚ B2 = m20 + m21 * B1 + m22 * B2 + m23 * B3) (h3 : K * derivative ℚ B3 = m30 + m31 * B1 + m32 * B2 + m33 * B3)
    (e : Q = a + b * B1 + c * B2 + d * B3) :
    K * derivative ℚ Q = (a' * K + b * m10 + c * m20 + d * m30) + (b' * K + b * m11 + c * m21 + d * m31) * B1 + (c' * K + b * m12 + c * m22 + d * m32) * B2 + (d' * K + b * m13 + c * m23 + d * m33) * B3 := by
  have h := congrArg (derivative ℚ) e
  simp only [map_add, Derivation.leibniz, smul_eq_mul] at h
  rw [ha, hb, hc, hd] at h
  linear_combination K * h + b * h1 + c * h2 + d * h3

set_option maxHeartbeats 1600000 in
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

set_option maxHeartbeats 1600000 in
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

set_option maxHeartbeats 1600000 in
lemma coeff_theta (F : PowerSeries ℚ) (k : ℕ) : coeff k (X * derivative ℚ F) = (k : ℚ) * coeff k F := by
  rcases k with _ | k
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

set_option maxHeartbeats 1600000 in
lemma theta2 (G : PowerSeries ℚ) : X * derivative ℚ (X * derivative ℚ G)
    = X * derivative ℚ G + X ^ 2 * derivative ℚ (derivative ℚ G) := by
  rw [Derivation.leibniz, derivative_X]
  simp only [smul_eq_mul]
  ring

set_option maxHeartbeats 1600000 in
lemma theta3 (G : PowerSeries ℚ) : X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))
    = X * derivative ℚ G + 3 * X ^ 2 * derivative ℚ (derivative ℚ G)
      + X ^ 3 * derivative ℚ (derivative ℚ (derivative ℚ G)) := by
  rw [theta2]
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul, nsmul_eq_mul,
    Derivation.map_one_eq_zero, mul_zero, add_zero]
  push_cast
  ring

set_option maxHeartbeats 1600000 in
lemma theta4 (G : PowerSeries ℚ) : X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))
    = X * derivative ℚ G + 7 * X ^ 2 * derivative ℚ (derivative ℚ G)
      + 6 * X ^ 3 * derivative ℚ (derivative ℚ (derivative ℚ G))
      + X ^ 4 * derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))) := by
  rw [theta3]
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul, nsmul_eq_mul,
    Derivation.map_one_eq_zero, mul_zero, add_zero, dOfNat, zero_mul, map_zero]
  push_cast
  ring

set_option maxHeartbeats 1600000 in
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

set_option maxHeartbeats 1600000 in
lemma dl0 : derivative ℚ (54 * X - 1376 * X ^ 2 + 8192 * X ^ 3 : PowerSeries ℚ) = 54 - 2752 * X + 24576 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl1 : derivative ℚ (2520 - 136320 * X + 1118208 * X ^ 2 + 196608 * X ^ 3 : PowerSeries ℚ) = -136320 + 2236416 * X + 589824 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl2 : derivative ℚ (-378 + 122256 * X - 2913024 * X ^ 2 + 23470080 * X ^ 3 + 6684672 * X ^ 4 : PowerSeries ℚ) = 122256 - 5826048 * X + 70410240 * X ^ 2 + 26738688 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl3 : derivative ℚ (-3402 * X + 223632 * X ^ 2 - 4405248 * X ^ 3 + 25092096 * X ^ 4 + 9437184 * X ^ 5 : PowerSeries ℚ) = -3402 + 447264 * X - 13215744 * X ^ 2 + 100368384 * X ^ 3 + 47185920 * X ^ 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl4 : derivative ℚ (-1701 * X ^ 2 + 74448 * X ^ 3 - 1036800 * X ^ 4 + 4366336 * X ^ 5 + 2097152 * X ^ 6 : PowerSeries ℚ) = -3402 * X + 223344 * X ^ 2 - 4147200 * X ^ 3 + 21831680 * X ^ 4 + 12582912 * X ^ 5 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl5 : derivative ℚ (1764 + 37632 * X - 6144 * X ^ 2 : PowerSeries ℚ) = 37632 - 12288 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl6 : derivative ℚ (-136320 + 2236416 * X + 589824 * X ^ 2 : PowerSeries ℚ) = 2236416 + 1179648 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl7 : derivative ℚ (124776 - 5962368 * X + 71528448 * X ^ 2 + 26935296 * X ^ 3 : PowerSeries ℚ) = -5962368 + 143056896 * X + 80805888 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl8 : derivative ℚ (-3780 + 569520 * X - 16128768 * X ^ 2 + 123838464 * X ^ 3 + 53870592 * X ^ 4 : PowerSeries ℚ) = 569520 - 32257536 * X + 371515392 * X ^ 2 + 215482368 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl9 : derivative ℚ (-6804 * X + 446976 * X ^ 2 - 8552448 * X ^ 3 + 46923776 * X ^ 4 + 22020096 * X ^ 5 : PowerSeries ℚ) = -6804 + 893952 * X - 25657344 * X ^ 2 + 187695104 * X ^ 3 + 110100480 * X ^ 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl10 : derivative ℚ (37632 - 12288 * X : PowerSeries ℚ) = -12288 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl11 : derivative ℚ (0 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl12 : derivative ℚ (1 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl13 : derivative ℚ (3 - 48 * X : PowerSeries ℚ) = -48 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl14 : derivative ℚ (-6 + 224 * X - 2048 * X ^ 2 : PowerSeries ℚ) = 224 - 4096 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl15 : derivative ℚ (-3 + 112 * X - 1024 * X ^ 2 : PowerSeries ℚ) = 112 - 2048 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl16 : derivative ℚ (6 - 192 * X + 1536 * X ^ 2 : PowerSeries ℚ) = -192 + 3072 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl17 : derivative ℚ (-324 + 10080 * X - 90624 * X ^ 2 + 196608 * X ^ 3 : PowerSeries ℚ) = 10080 - 181248 * X + 589824 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl18 : derivative ℚ (-486 + 28608 * X - 668160 * X ^ 2 + 7192576 * X ^ 3 - 29360128 * X ^ 4 : PowerSeries ℚ) = 28608 - 1336320 * X + 21577728 * X ^ 2 - 117440512 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl19 : derivative ℚ (324 - 10944 * X + 54784 * X ^ 2 + 1253376 * X ^ 3 - 10485760 * X ^ 4 : PowerSeries ℚ) = -10944 + 109568 * X + 3760128 * X ^ 2 - 41943040 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl20 : derivative ℚ (486 - 25152 * X + 488960 * X ^ 2 - 4292608 * X ^ 3 + 14680064 * X ^ 4 : PowerSeries ℚ) = -25152 + 977920 * X - 12877824 * X ^ 2 + 58720256 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma nz_fu : (1 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

set_option maxHeartbeats 1600000 in
lemma nz_f : (X ^ 0 * (1) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_fu

set_option maxHeartbeats 1600000 in
lemma nz_wu : (16 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

set_option maxHeartbeats 1600000 in
lemma nz_w : (X ^ 0 * (16) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_wu

set_option maxHeartbeats 1600000 in
lemma nz_cu : (5832 - 297216 * X + 5556224 * X ^ 2 - 45088768 * X ^ 3 + 134217728 * X ^ 4 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

set_option maxHeartbeats 1600000 in
lemma nz_c : (X ^ 1 * (5832 - 297216 * X + 5556224 * X ^ 2 - 45088768 * X ^ 3 + 134217728 * X ^ 4) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_cu

set_option maxHeartbeats 1600000 in
lemma nz_gu : (3969 - 145152 * X + 1262592 * X ^ 2 + 1179648 * X ^ 3 + 262144 * X ^ 4 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

set_option maxHeartbeats 1600000 in
lemma nz_g : (X ^ 0 * (3969 - 145152 * X + 1262592 * X ^ 2 + 1179648 * X ^ 3 + 262144 * X ^ 4) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_gu

set_option maxHeartbeats 1600000 in
lemma nz_2u : (1 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

set_option maxHeartbeats 1600000 in
lemma nz_2 : (X ^ 0 * (1) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_2u

set_option maxHeartbeats 1600000 in
lemma nz_3u : (1 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

set_option maxHeartbeats 1600000 in
lemma nz_3 : (X ^ 0 * (1) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_3u

set_option maxHeartbeats 1600000 in
lemma hB1 (T G : PowerSeries ℚ) (hT : (2 * T) ^ 4 * X - (T + 1) ^ 3 * (T - 1) = 0) (hG : G = T) : (54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * derivative ℚ T = (3 - 48 * X) + (-6 + 224 * X - 2048 * X ^ 2) * T + (-3 + 112 * X - 1024 * X ^ 2) * T ^ 2 + (6 - 192 * X + 1536 * X ^ 2) * T ^ 3 := by
  have h := congrArg (derivative ℚ) hT
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, dOfNat, Derivation.map_natCast, Derivation.map_one_eq_zero,
    Nat.reduceSub, pow_one] at h
  have hm : (X ^ 0 * (16)) * ((54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * derivative ℚ T - ((3 - 48 * X) + (-6 + 224 * X - 2048 * X ^ 2) * T + (-3 + 112 * X - 1024 * X ^ 2) * T ^ 2 + (6 - 192 * X + 1536 * X ^ 2) * T ^ 3)) = 0 := by
    linear_combination (-39 - 30 * T + 39 * T ^ 2 + 30 * T ^ 3 + 992 * X + 544 * X * T - 672 * X * T ^ 2 - 1248 * X * T ^ 3 - 5888 * X ^ 2 + 1024 * X ^ 2 * T - 2304 * X ^ 2 * T ^ 2 + 16896 * X ^ 2 * T ^ 3 - 32768 * X ^ 3 * T + 49152 * X ^ 3 * T ^ 2 - 73728 * X ^ 3 * T ^ 3) * h + (-48 + 78 * derivative ℚ T + 192 * T - 96 * T * derivative ℚ T - 336 * T ^ 2 - 120 * T ^ 2 * derivative ℚ T + 480 * T ^ 3 + 768 * X - 1120 * X * derivative ℚ T - 5120 * X * T + 1152 * X * T * derivative ℚ T + 8448 * X * T ^ 2 + 4992 * X * T ^ 2 * derivative ℚ T - 12288 * X * T ^ 3 - 10240 * X ^ 2 * derivative ℚ T + 32768 * X ^ 2 * T + 18432 * X ^ 2 * T * derivative ℚ T - 49152 * X ^ 2 * T ^ 2 - 67584 * X ^ 2 * T ^ 2 * derivative ℚ T + 73728 * X ^ 2 * T ^ 3 + 131072 * X ^ 3 * derivative ℚ T - 196608 * X ^ 3 * T * derivative ℚ T + 294912 * X ^ 3 * T ^ 2 * derivative ℚ T) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_w
  linear_combination this

set_option maxHeartbeats 1600000 in
lemma hB2 (T G : PowerSeries ℚ) (hT : (2 * T) ^ 4 * X - (T + 1) ^ 3 * (T - 1) = 0) (hG : G = T) : (54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * derivative ℚ (T ^ 2) = (12 - 192 * X) + (30 - 480 * X) * T + (-12 + 448 * X - 4096 * X ^ 2) * T ^ 2 + (-30 + 608 * X - 2048 * X ^ 2) * T ^ 3 := by
  have hd : derivative ℚ (T ^ 2) = 2 * T ^ 1 * derivative ℚ T := by
    rw [Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.reduceSub, pow_one]
    try push_cast
    try ring
  rw [hd]
  have hm : (X ^ 0 * (1)) * ((54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * (2 * T ^ 1 * derivative ℚ T) - ((12 - 192 * X) + (30 - 480 * X) * T + (-12 + 448 * X - 4096 * X ^ 2) * T ^ 2 + (-30 + 608 * X - 2048 * X ^ 2) * T ^ 3)) = 0 := by
    linear_combination (2 * T) * hB1 T G hT hG + (-12 + 192 * X) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_2
  linear_combination this

set_option maxHeartbeats 1600000 in
lemma hB3 (T G : PowerSeries ℚ) (hT : (2 * T) ^ 4 * X - (T + 1) ^ 3 * (T - 1) = 0) (hG : G = T) : (54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * derivative ℚ (T ^ 3) = (-45 + 192 * X) + (-72 + 96 * X) * T + (45 - 720 * X) * T ^ 2 + (72 + 288 * X - 6144 * X ^ 2) * T ^ 3 := by
  have hd : derivative ℚ (T ^ 3) = 3 * T ^ 2 * derivative ℚ T := by
    rw [Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.reduceSub, pow_one]
    try push_cast
    try ring
  rw [hd]
  have hm : (X ^ 0 * (1)) * ((54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * (3 * T ^ 2 * derivative ℚ T) - ((-45 + 192 * X) + (-72 + 96 * X) * T + (45 - 720 * X) * T ^ 2 + (72 + 288 * X - 6144 * X ^ 2) * T ^ 3)) = 0 := by
    linear_combination (3 * T ^ 2) * hB1 T G hT hG + (45 - 18 * T - 192 * X + 288 * X * T) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_3
  linear_combination this

set_option maxHeartbeats 1600000 in
lemma e0 (T G : PowerSeries ℚ) (hT : (2 * T) ^ 4 * X - (T + 1) ^ 3 * (T - 1) = 0) (hG : G = T) : ((1) * G) = (0) + (1) * T + (0) * T ^ 2 + (0) * T ^ 3 := by
  have hm : (X ^ 0 * (1)) * (((1) * G) - ((0) + (1) * T + (0) * T ^ 2 + (0) * T ^ 3)) = 0 := by
    linear_combination (1) * hG + (0) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_f
  linear_combination this

set_option maxHeartbeats 1600000 in
lemma e1 (T G : PowerSeries ℚ) (hT : (2 * T) ^ 4 * X - (T + 1) ^ 3 * (T - 1) = 0) (hG : G = T) : ((54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * derivative ℚ ((1) * G)) = (3 - 48 * X) + (-6 + 224 * X - 2048 * X ^ 2) * T + (-3 + 112 * X - 1024 * X ^ 2) * T ^ 2 + (6 - 192 * X + 1536 * X ^ 2) * T ^ 3 := by
  have h := modk_d T (T ^ 2) (T ^ 3) ((1) * G) (54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) (0) (1) (0) (0) (0) (0) (0) (0) (3 - 48 * X) (-6 + 224 * X - 2048 * X ^ 2) (-3 + 112 * X - 1024 * X ^ 2) (6 - 192 * X + 1536 * X ^ 2) (12 - 192 * X) (30 - 480 * X) (-12 + 448 * X - 4096 * X ^ 2) (-30 + 608 * X - 2048 * X ^ 2) (-45 + 192 * X) (-72 + 96 * X) (45 - 720 * X) (72 + 288 * X - 6144 * X ^ 2)
    dl11 dl12 dl11 dl11 (hB1 T G hT hG) (hB2 T G hT hG) (hB3 T G hT hG) (e0 T G hT hG)
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma e2 (T G : PowerSeries ℚ) (hT : (2 * T) ^ 4 * X - (T + 1) ^ 3 * (T - 1) = 0) (hG : G = T) : ((54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * derivative ℚ ((54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * derivative ℚ ((1) * G))) = (-324 + 10080 * X - 90624 * X ^ 2 + 196608 * X ^ 3) + (-486 + 28608 * X - 668160 * X ^ 2 + 7192576 * X ^ 3 - 29360128 * X ^ 4) * T + (324 - 10944 * X + 54784 * X ^ 2 + 1253376 * X ^ 3 - 10485760 * X ^ 4) * T ^ 2 + (486 - 25152 * X + 488960 * X ^ 2 - 4292608 * X ^ 3 + 14680064 * X ^ 4) * T ^ 3 := by
  have h := modk_d T (T ^ 2) (T ^ 3) ((54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * derivative ℚ ((1) * G)) (54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) (3 - 48 * X) (-6 + 224 * X - 2048 * X ^ 2) (-3 + 112 * X - 1024 * X ^ 2) (6 - 192 * X + 1536 * X ^ 2) (-48) (224 - 4096 * X) (112 - 2048 * X) (-192 + 3072 * X) (3 - 48 * X) (-6 + 224 * X - 2048 * X ^ 2) (-3 + 112 * X - 1024 * X ^ 2) (6 - 192 * X + 1536 * X ^ 2) (12 - 192 * X) (30 - 480 * X) (-12 + 448 * X - 4096 * X ^ 2) (-30 + 608 * X - 2048 * X ^ 2) (-45 + 192 * X) (-72 + 96 * X) (45 - 720 * X) (72 + 288 * X - 6144 * X ^ 2)
    dl13 dl14 dl15 dl16 (hB1 T G hT hG) (hB2 T G hT hG) (hB3 T G hT hG) (e1 T G hT hG)
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma e3 (T G : PowerSeries ℚ) (hT : (2 * T) ^ 4 * X - (T + 1) ^ 3 * (T - 1) = 0) (hG : G = T) : ((54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * derivative ℚ ((54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * derivative ℚ ((54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * derivative ℚ ((1) * G)))) = (-19440 + 1685088 * X - 51108864 * X ^ 2 + 709042176 * X ^ 3 - 4580966400 * X ^ 4 + 11072962560 * X ^ 5) + (-22356 + 2638080 * X - 130836480 * X ^ 2 + 3354230784 * X ^ 3 - 46209433600 * X ^ 4 + 323498278912 * X ^ 5 - 901943132160 * X ^ 6) * T + (19440 - 1936512 * X + 59907072 * X ^ 2 - 653967360 * X ^ 3 - 749207552 * X ^ 4 + 57461964800 * X ^ 5 - 270582939648 * X ^ 6) * T ^ 2 + (22356 - 2238912 * X + 93182976 * X ^ 2 - 2027274240 * X ^ 3 + 24099422208 * X ^ 4 - 147949879296 * X ^ 5 + 367219703808 * X ^ 6) * T ^ 3 := by
  have h := modk_d T (T ^ 2) (T ^ 3) ((54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * derivative ℚ ((54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * derivative ℚ ((1) * G))) (54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) (-324 + 10080 * X - 90624 * X ^ 2 + 196608 * X ^ 3) (-486 + 28608 * X - 668160 * X ^ 2 + 7192576 * X ^ 3 - 29360128 * X ^ 4) (324 - 10944 * X + 54784 * X ^ 2 + 1253376 * X ^ 3 - 10485760 * X ^ 4) (486 - 25152 * X + 488960 * X ^ 2 - 4292608 * X ^ 3 + 14680064 * X ^ 4) (10080 - 181248 * X + 589824 * X ^ 2) (28608 - 1336320 * X + 21577728 * X ^ 2 - 117440512 * X ^ 3) (-10944 + 109568 * X + 3760128 * X ^ 2 - 41943040 * X ^ 3) (-25152 + 977920 * X - 12877824 * X ^ 2 + 58720256 * X ^ 3) (3 - 48 * X) (-6 + 224 * X - 2048 * X ^ 2) (-3 + 112 * X - 1024 * X ^ 2) (6 - 192 * X + 1536 * X ^ 2) (12 - 192 * X) (30 - 480 * X) (-12 + 448 * X - 4096 * X ^ 2) (-30 + 608 * X - 2048 * X ^ 2) (-45 + 192 * X) (-72 + 96 * X) (45 - 720 * X) (72 + 288 * X - 6144 * X ^ 2)
    dl17 dl18 dl19 dl20 (hB1 T G hT hG) (hB2 T G hT hG) (hB3 T G hT hG) (e2 T G hT hG)
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma hZ (T G : PowerSeries ℚ) (hT : (2 * T) ^ 4 * X - (T + 1) ^ 3 * (T - 1) = 0) (hG : G = T) : (2520 - 136320 * X + 1118208 * X ^ 2 + 196608 * X ^ 3) * G + (-378 + 122256 * X - 2913024 * X ^ 2 + 23470080 * X ^ 3 + 6684672 * X ^ 4) * derivative ℚ G + (-3402 * X + 223632 * X ^ 2 - 4405248 * X ^ 3 + 25092096 * X ^ 4 + 9437184 * X ^ 5) * derivative ℚ (derivative ℚ G) + (-1701 * X ^ 2 + 74448 * X ^ 3 - 1036800 * X ^ 4 + 4366336 * X ^ 5 + 2097152 * X ^ 6) * derivative ℚ (derivative ℚ (derivative ℚ G)) = 1764 + 37632 * X - 6144 * X ^ 2 := by
  have h : (14696640 * X - 1544002560 * X ^ 2 + 61039558656 * X ^ 3 - 1202250842112 * X ^ 4 + 12639308611584 * X ^ 5 - 67622783680512 * X ^ 6 + 141218524692480 * X ^ 7 + 26388279066624 * X ^ 8) * ((1) * G) + (-40824 + 6172416 * X - 176910336 * X ^ 2 + 1884831744 * X ^ 3 - 9308209152 * X ^ 4 + 20124270592 * X ^ 5 + 57982058496 * X ^ 6) * ((54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * derivative ℚ ((1) * G)) + (3402 - 259488 * X + 5262336 * X ^ 2 - 30523392 * X ^ 3 - 18874368 * X ^ 4) * ((54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * derivative ℚ ((54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * derivative ℚ ((1) * G))) + (-63 + 1152 * X + 512 * X ^ 2) * ((54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * derivative ℚ ((54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * derivative ℚ ((54 * X - 1376 * X ^ 2 + 8192 * X ^ 3) * derivative ℚ ((1) * G)))) = 10287648 * X - 304819200 * X ^ 2 - 1419485184 * X ^ 3 + 131381329920 * X ^ 4 - 1494157885440 * X ^ 5 + 5327906930688 * X ^ 6 - 824633720832 * X ^ 7 := by
    linear_combination (14696640 * X - 1544002560 * X ^ 2 + 61039558656 * X ^ 3 - 1202250842112 * X ^ 4 + 12639308611584 * X ^ 5 - 67622783680512 * X ^ 6 + 141218524692480 * X ^ 7 + 26388279066624 * X ^ 8) * e0 T G hT hG + (-40824 + 6172416 * X - 176910336 * X ^ 2 + 1884831744 * X ^ 3 - 9308209152 * X ^ 4 + 20124270592 * X ^ 5 + 57982058496 * X ^ 6) * e1 T G hT hG + (3402 - 259488 * X + 5262336 * X ^ 2 - 30523392 * X ^ 3 - 18874368 * X ^ 4) * e2 T G hT hG + (-63 + 1152 * X + 512 * X ^ 2) * e3 T G hT hG
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, dOfNat, Derivation.map_natCast, Derivation.map_one_eq_zero,
    Nat.reduceSub, pow_one] at h
  have hm : (X ^ 1 * (5832 - 297216 * X + 5556224 * X ^ 2 - 45088768 * X ^ 3 + 134217728 * X ^ 4)) * ((2520 - 136320 * X + 1118208 * X ^ 2 + 196608 * X ^ 3) * G + (-378 + 122256 * X - 2913024 * X ^ 2 + 23470080 * X ^ 3 + 6684672 * X ^ 4) * derivative ℚ G + (-3402 * X + 223632 * X ^ 2 - 4405248 * X ^ 3 + 25092096 * X ^ 4 + 9437184 * X ^ 5) * derivative ℚ (derivative ℚ G) + (-1701 * X ^ 2 + 74448 * X ^ 3 - 1036800 * X ^ 4 + 4366336 * X ^ 5 + 2097152 * X ^ 6) * derivative ℚ (derivative ℚ (derivative ℚ G)) - (1764 + 37632 * X - 6144 * X ^ 2)) = 0 := by
    linear_combination h
  have := (mul_eq_zero.mp hm).resolve_left nz_c
  linear_combination this

set_option maxHeartbeats 1600000 in
lemma hT3 (T G : PowerSeries ℚ) (hT : (2 * T) ^ 4 * X - (T + 1) ^ 3 * (T - 1) = 0) (hG : G = T) : (-120 * X + 21120 * X ^ 2) * G + (18 * X - 14640 * X ^ 2 + 1954560 * X ^ 3) * derivative ℚ G + (402 * X ^ 2 - 268800 * X ^ 3 + 7000320 * X ^ 4) * derivative ℚ (derivative ℚ G) + (4209 * X ^ 3 - 428080 * X ^ 4 + 5501440 * X ^ 5) * derivative ℚ (derivative ℚ (derivative ℚ G)) + (3672 * X ^ 4 - 160800 * X ^ 5 + 1323008 * X ^ 6) * derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))) + (594 * X ^ 5 - 15136 * X ^ 6 + 90112 * X ^ 7) * derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) - (-84 * X) = 0 := by
  have h0 := hZ T G hT hG
  have hp1 : (2520 - 136320 * X + 1118208 * X ^ 2 + 196608 * X ^ 3) * G + (-378 + 122256 * X - 2913024 * X ^ 2 + 23470080 * X ^ 3 + 6684672 * X ^ 4) * derivative ℚ G + (-3402 * X + 223632 * X ^ 2 - 4405248 * X ^ 3 + 25092096 * X ^ 4 + 9437184 * X ^ 5) * derivative ℚ (derivative ℚ G) + (-1701 * X ^ 2 + 74448 * X ^ 3 - 1036800 * X ^ 4 + 4366336 * X ^ 5 + 2097152 * X ^ 6) * derivative ℚ (derivative ℚ (derivative ℚ G)) = 1764 + 37632 * X - 6144 * X ^ 2 := by linear_combination h0
  have h1 := ord3_d G (2520 - 136320 * X + 1118208 * X ^ 2 + 196608 * X ^ 3) (-136320 + 2236416 * X + 589824 * X ^ 2) (-378 + 122256 * X - 2913024 * X ^ 2 + 23470080 * X ^ 3 + 6684672 * X ^ 4) (122256 - 5826048 * X + 70410240 * X ^ 2 + 26738688 * X ^ 3) (-3402 * X + 223632 * X ^ 2 - 4405248 * X ^ 3 + 25092096 * X ^ 4 + 9437184 * X ^ 5) (-3402 + 447264 * X - 13215744 * X ^ 2 + 100368384 * X ^ 3 + 47185920 * X ^ 4) (-1701 * X ^ 2 + 74448 * X ^ 3 - 1036800 * X ^ 4 + 4366336 * X ^ 5 + 2097152 * X ^ 6) (-3402 * X + 223344 * X ^ 2 - 4147200 * X ^ 3 + 21831680 * X ^ 4 + 12582912 * X ^ 5) (1764 + 37632 * X - 6144 * X ^ 2) (37632 - 12288 * X) dl1 dl2 dl3 dl4 dl5 hp1
  have hp2 : (-136320 + 2236416 * X + 589824 * X ^ 2) * G + (124776 - 5962368 * X + 71528448 * X ^ 2 + 26935296 * X ^ 3) * derivative ℚ G + (-3780 + 569520 * X - 16128768 * X ^ 2 + 123838464 * X ^ 3 + 53870592 * X ^ 4) * derivative ℚ (derivative ℚ G) + (-6804 * X + 446976 * X ^ 2 - 8552448 * X ^ 3 + 46923776 * X ^ 4 + 22020096 * X ^ 5) * derivative ℚ (derivative ℚ (derivative ℚ G)) + (-1701 * X ^ 2 + 74448 * X ^ 3 - 1036800 * X ^ 4 + 4366336 * X ^ 5 + 2097152 * X ^ 6) * derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))) = 37632 - 12288 * X := by linear_combination h1
  have h2 := ord4_d G (-136320 + 2236416 * X + 589824 * X ^ 2) (2236416 + 1179648 * X) (124776 - 5962368 * X + 71528448 * X ^ 2 + 26935296 * X ^ 3) (-5962368 + 143056896 * X + 80805888 * X ^ 2) (-3780 + 569520 * X - 16128768 * X ^ 2 + 123838464 * X ^ 3 + 53870592 * X ^ 4) (569520 - 32257536 * X + 371515392 * X ^ 2 + 215482368 * X ^ 3) (-6804 * X + 446976 * X ^ 2 - 8552448 * X ^ 3 + 46923776 * X ^ 4 + 22020096 * X ^ 5) (-6804 + 893952 * X - 25657344 * X ^ 2 + 187695104 * X ^ 3 + 110100480 * X ^ 4) (-1701 * X ^ 2 + 74448 * X ^ 3 - 1036800 * X ^ 4 + 4366336 * X ^ 5 + 2097152 * X ^ 6) (-3402 * X + 223344 * X ^ 2 - 4147200 * X ^ 3 + 21831680 * X ^ 4 + 12582912 * X ^ 5) (37632 - 12288 * X) (-12288) dl6 dl7 dl8 dl9 dl4 dl10 hp2
  have hm : (X ^ 0 * (3969 - 145152 * X + 1262592 * X ^ 2 + 1179648 * X ^ 3 + 262144 * X ^ 4)) * ((-120 * X + 21120 * X ^ 2) * G + (18 * X - 14640 * X ^ 2 + 1954560 * X ^ 3) * derivative ℚ G + (402 * X ^ 2 - 268800 * X ^ 3 + 7000320 * X ^ 4) * derivative ℚ (derivative ℚ G) + (4209 * X ^ 3 - 428080 * X ^ 4 + 5501440 * X ^ 5) * derivative ℚ (derivative ℚ (derivative ℚ G)) + (3672 * X ^ 4 - 160800 * X ^ 5 + 1323008 * X ^ 6) * derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))) + (594 * X ^ 5 - 15136 * X ^ 6 + 90112 * X ^ 7) * derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) - (-84 * X)) = 0 := by
    linear_combination (-189 * X + 16320 * X ^ 2 + 22016 * X ^ 3) * h0 + (-252 * X ^ 2 - 20736 * X ^ 3 - 20480 * X ^ 4) * h1 + (-1386 * X ^ 3 + 25344 * X ^ 4 + 11264 * X ^ 5) * h2
  exact (mul_eq_zero.mp hm).resolve_left nz_g

set_option maxHeartbeats 1600000 in
lemma hTC (T G : PowerSeries ℚ) (hT : (2 * T) ^ 4 * X - (T + 1) ^ 3 * (T - 1) = 0) (hG : G = T) : C (-120 : ℚ) * (X ^ 1 * (G)) + C (21120 : ℚ) * (X ^ 2 * (G)) + C (258 : ℚ) * (X ^ 0 * (X * derivative ℚ G)) + C (-464 : ℚ) * (X ^ 1 * (X * derivative ℚ G)) + C (181760 : ℚ) * (X ^ 2 * (X * derivative ℚ G)) + C (-1533 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) + C (3440 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) + C (543488 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) + C (2967 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (6960 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (717312 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (-2268 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) + C (-9440 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) + C (421888 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) + C (594 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))))) + C (-15136 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))))) + C (90112 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))))) - (C (-84 : ℚ) * X ^ 1) = 0 := by
  have h := hT3 T G hT hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h + (-1533 + 3440 * X + 543488 * X ^ 2) * theta2 G + (2967 + 6960 * X + 717312 * X ^ 2) * theta3 G + (-2268 - 9440 * X + 421888 * X ^ 2) * theta4 G + (594 - 15136 * X + 90112 * X ^ 2) * theta5 G

set_option maxHeartbeats 1600000 in
lemma hrec (T G : PowerSeries ℚ) (hT : (2 * T) ^ 4 * X - (T + 1) ^ 3 * (T - 1) = 0) (hG : G = T) (N : ℕ) : ((258) * ((N : ℚ) + 2) ^ 1 + (-1533) * ((N : ℚ) + 2) ^ 2 + (2967) * ((N : ℚ) + 2) ^ 3 + (-2268) * ((N : ℚ) + 2) ^ 4 + (594) * ((N : ℚ) + 2) ^ 5) * coeff (N + 2) G + ((2520) * ((N : ℚ) + 2) ^ 0 + (-24384) * ((N : ℚ) + 2) ^ 1 + (77280) * ((N : ℚ) + 2) ^ 2 + (-106640) * ((N : ℚ) + 2) ^ 3 + (66240) * ((N : ℚ) + 2) ^ 4 + (-15136) * ((N : ℚ) + 2) ^ 5) * coeff (N + 1) G + ((-40320) * ((N : ℚ) + 2) ^ 0 + (324096) * ((N : ℚ) + 2) ^ 1 + (-844032) * ((N : ℚ) + 2) ^ 2 + (946688) * ((N : ℚ) + 2) ^ 3 + (-479232) * ((N : ℚ) + 2) ^ 4 + (90112) * ((N : ℚ) + 2) ^ 5) * coeff (N + 0) G = 0 := by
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
  have e0_4 : coeff (N + 2) (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) = ((N : ℚ) + 2) ^ 4 * coeff (N + 2) G := by
    rw [show N + 2 = N + 2 + 0 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e1_4 : coeff (N + 2) (X ^ 1 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) = ((N : ℚ) + 1) ^ 4 * coeff (N + 1) G := by
    rw [show N + 2 = N + 1 + 1 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e2_4 : coeff (N + 2) (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) = ((N : ℚ) + 0) ^ 4 * coeff (N + 0) G := by
    rw [show N + 2 = N + 0 + 2 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e0_5 : coeff (N + 2) (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))))) = ((N : ℚ) + 2) ^ 5 * coeff (N + 2) G := by
    rw [show N + 2 = N + 2 + 0 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e1_5 : coeff (N + 2) (X ^ 1 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))))) = ((N : ℚ) + 1) ^ 5 * coeff (N + 1) G := by
    rw [show N + 2 = N + 1 + 1 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e2_5 : coeff (N + 2) (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))))) = ((N : ℚ) + 0) ^ 5 * coeff (N + 0) G := by
    rw [show N + 2 = N + 0 + 2 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have s1 : coeff (N + 2) (X ^ 1 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [map_add, map_sub, coeff_C_mul, e1_0, e2_0, e0_1, e1_1, e2_1, e0_2, e1_2, e2_2, e0_3, e1_3, e2_3, e0_4, e1_4, e2_4, e0_5, e1_5, e2_5, s1, map_zero, mul_zero, sub_zero, add_zero] at h
  linear_combination h


open OMA.S_oeis_a107026 in
lemma sol : ∀ G : ℚ⟦X⟧, coeff 0 G = 1 →
    (2 * G) ^ 4 * X - (G + 1) ^ 3 * (G - 1) = 0 →
    ∀ n : ℕ, 2 ≤ n →
      3 * (n : ℚ) * (3 * (n : ℚ) - 1) * (3 * (n : ℚ) - 2) * (22 * (n : ℚ) ^ 2 - 62 * (n : ℚ) + 43) * coeff n G
        + 8 * (-1892 * (n : ℚ) ^ 5 + 8280 * (n : ℚ) ^ 4 - 13330 * (n : ℚ) ^ 3 + 9660 * (n : ℚ) ^ 2 - 3048 * (n : ℚ) + 315) * coeff (n - 1) G
        + 128 * (4 * (n : ℚ) - 7) * (2 * (n : ℚ) - 3) * (4 * (n : ℚ) - 5) * (22 * (n : ℚ) ^ 2 - 18 * (n : ℚ) + 3) * coeff (n - 2) G = 0 := by
  intro G _ hT n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
  have h := OMA.PB.hrec G G hT rfl N
  have t1 : N + 2 - 1 = N + 1 := by omega
  have t2 : N + 2 - 2 = N + 0 := by omega
  simp only [t1, t2]
  push_cast
  linear_combination h

end OMA.PB

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a107026.main := by
  intro G h0 h1
  exact ⟨OMA.PA.sol _ h0 h1, OMA.PB.sol _ h0 h1⟩
