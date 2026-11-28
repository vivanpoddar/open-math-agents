import OMAStatements.S_oeis_a045743
import Mathlib

namespace OMA.P045743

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
lemma dl0 : derivative ℚ (-5 * X - 32 * X ^ 2 + 512 * X ^ 3 + 256 * X ^ 4 : PowerSeries ℚ) = -5 - 64 * X + 1536 * X ^ 2 + 1024 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl1 : derivative ℚ (39600 - 95160 * X - 50688 * X ^ 2 - 111360 * X ^ 3 - 12288 * X ^ 4 : PowerSeries ℚ) = -95160 - 101376 * X - 334080 * X ^ 2 - 49152 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl2 : derivative ℚ (-13920 + 357936 * X - 444720 * X ^ 2 - 3047424 * X ^ 3 - 2962944 * X ^ 4 - 417792 * X ^ 5 : PowerSeries ℚ) = 357936 - 889440 * X - 9142272 * X ^ 2 - 11851776 * X ^ 3 - 2088960 * X ^ 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl3 : derivative ℚ (-1725 - 13680 * X + 396576 * X ^ 2 - 339840 * X ^ 3 - 4976640 * X ^ 4 - 3895296 * X ^ 5 - 589824 * X ^ 6 : PowerSeries ℚ) = -13680 + 793152 * X - 1019520 * X ^ 2 - 19906560 * X ^ 3 - 19476480 * X ^ 4 - 3538944 * X ^ 5 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl4 : derivative ℚ (-575 * X - 2240 * X ^ 2 + 79136 * X ^ 3 - 44800 * X ^ 4 - 1187840 * X ^ 5 - 827392 * X ^ 6 - 131072 * X ^ 7 : PowerSeries ℚ) = -575 - 4480 * X + 237408 * X ^ 2 - 179200 * X ^ 3 - 5939200 * X ^ 4 - 4964352 * X ^ 5 - 917504 * X ^ 6 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl5 : derivative ℚ (15330 - 42624 * X - 6336 * X ^ 2 - 3072 * X ^ 3 : PowerSeries ℚ) = -42624 - 12672 * X - 9216 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl6 : derivative ℚ (0 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl7 : derivative ℚ (1 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl8 : derivative ℚ (12 * X + 112 * X ^ 2 : PowerSeries ℚ) = 12 + 224 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl9 : derivative ℚ (-40 * X - 352 * X ^ 2 - 64 * X ^ 3 : PowerSeries ℚ) = -40 - 704 * X - 192 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl10 : derivative ℚ (23 * X + 144 * X ^ 2 + 64 * X ^ 3 : PowerSeries ℚ) = 23 + 288 * X + 192 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl11 : derivative ℚ (28 * X ^ 2 + 64 * X ^ 3 : PowerSeries ℚ) = 56 * X + 192 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl12 : derivative ℚ (-60 * X - 1116 * X ^ 2 + 7040 * X ^ 3 + 120320 * X ^ 4 + 70656 * X ^ 5 : PowerSeries ℚ) = -60 - 2232 * X + 21120 * X ^ 2 + 481280 * X ^ 3 + 353280 * X ^ 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl13 : derivative ℚ (200 * X + 3480 * X ^ 2 - 24944 * X ^ 3 - 361984 * X ^ 4 - 288768 * X ^ 5 - 45056 * X ^ 6 : PowerSeries ℚ) = 200 + 6960 * X - 74832 * X ^ 2 - 1447936 * X ^ 3 - 1443840 * X ^ 4 - 270336 * X ^ 5 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl14 : derivative ℚ (-115 * X - 1464 * X ^ 2 + 18704 * X ^ 3 + 122752 * X ^ 4 + 131072 * X ^ 5 + 36864 * X ^ 6 : PowerSeries ℚ) = -115 - 2928 * X + 56112 * X ^ 2 + 491008 * X ^ 3 + 655360 * X ^ 4 + 221184 * X ^ 5 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl15 : derivative ℚ (-90 * X ^ 2 - 1344 * X ^ 3 + 20480 * X ^ 4 + 80896 * X ^ 5 + 40960 * X ^ 6 : PowerSeries ℚ) = -180 * X - 4032 * X ^ 2 + 81920 * X ^ 3 + 404480 * X ^ 4 + 245760 * X ^ 5 := by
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
lemma nz_wu : (1 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

set_option maxHeartbeats 1600000 in
lemma nz_w : (X ^ 0 * (1) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_wu

set_option maxHeartbeats 1600000 in
lemma nz_cu : (-250 - 4800 * X + 46080 * X ^ 2 + 955904 * X ^ 3 - 4227072 * X ^ 4 - 56623104 * X ^ 5 + 216137728 * X ^ 6 + 390070272 * X ^ 7 + 201326592 * X ^ 8 + 33554432 * X ^ 9 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

set_option maxHeartbeats 1600000 in
lemma nz_c : (X ^ 5 * (-250 - 4800 * X + 46080 * X ^ 2 + 955904 * X ^ 3 - 4227072 * X ^ 4 - 56623104 * X ^ 5 + 216137728 * X ^ 6 + 390070272 * X ^ 7 + 201326592 * X ^ 8 + 33554432 * X ^ 9) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_cu

set_option maxHeartbeats 1600000 in
lemma nz_gu : (-115 + 288 * X + 2208 * X ^ 2 + 512 * X ^ 3 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

set_option maxHeartbeats 1600000 in
lemma nz_g : (X ^ 0 * (-115 + 288 * X + 2208 * X ^ 2 + 512 * X ^ 3) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_gu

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
lemma hB1 (T G : PowerSeries ℚ) (hT : X * T ^ 4 = (1 - T) * (1 - 3 * T + T ^ 2)) (hG : G = T) : (-5 * X - 32 * X ^ 2 + 512 * X ^ 3 + 256 * X ^ 4) * derivative ℚ T = (12 * X + 112 * X ^ 2) + (-40 * X - 352 * X ^ 2 - 64 * X ^ 3) * T + (23 * X + 144 * X ^ 2 + 64 * X ^ 3) * T ^ 2 + (28 * X ^ 2 + 64 * X ^ 3) * T ^ 3 := by
  have h := congrArg (derivative ℚ) hT
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, dOfNat, Derivation.map_natCast, Derivation.map_one_eq_zero,
    Nat.reduceSub, pow_one] at h
  have hm : (X ^ 0 * (1)) * ((-5 * X - 32 * X ^ 2 + 512 * X ^ 3 + 256 * X ^ 4) * derivative ℚ T - ((12 * X + 112 * X ^ 2) + (-40 * X - 352 * X ^ 2 - 64 * X ^ 3) * T + (23 * X + 144 * X ^ 2 + 64 * X ^ 3) * T ^ 2 + (28 * X ^ 2 + 64 * X ^ 3) * T ^ 3)) = 0 := by
    linear_combination (-12 * X + 25 * X * T - 8 * X * T ^ 2 - 92 * X ^ 2 + 216 * X ^ 2 * T - 83 * X ^ 2 * T ^ 2 - 8 * X ^ 2 * T ^ 3 + 976 * X ^ 3 - 1696 * X ^ 3 * T + 368 * X ^ 3 * T ^ 2 - 76 * X ^ 3 * T ^ 3 + 64 * X ^ 4 * T + 192 * X ^ 4 * T ^ 2 + 448 * X ^ 4 * T ^ 3) * h + (12 * X - 43 * X * derivative ℚ T + 8 * X * T + 24 * X * T * derivative ℚ T + 7 * X * T ^ 2 + 8 * X * T ^ 3 + 112 * X ^ 2 - 336 * X ^ 2 * derivative ℚ T + 96 * X ^ 2 * T + 256 * X ^ 2 * T * derivative ℚ T + 80 * X ^ 2 * T ^ 2 + 32 * X ^ 2 * T ^ 2 * derivative ℚ T + 76 * X ^ 2 * T ^ 3 + 3392 * X ^ 3 * derivative ℚ T - 64 * X ^ 3 * T - 1024 * X ^ 3 * T * derivative ℚ T - 192 * X ^ 3 * T ^ 2 + 304 * X ^ 3 * T ^ 2 * derivative ℚ T - 448 * X ^ 3 * T ^ 3 - 256 * X ^ 4 * derivative ℚ T - 768 * X ^ 4 * T * derivative ℚ T - 1792 * X ^ 4 * T ^ 2 * derivative ℚ T) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_w
  linear_combination this

set_option maxHeartbeats 1600000 in
lemma hB2 (T G : PowerSeries ℚ) (hT : X * T ^ 4 = (1 - T) * (1 - 3 * T + T ^ 2)) (hG : G = T) : (-5 * X - 32 * X ^ 2 + 512 * X ^ 3 + 256 * X ^ 4) * derivative ℚ (T ^ 2) = (56 * X + 128 * X ^ 2) + (-200 * X - 288 * X ^ 2) * T + (144 * X - 192 * X ^ 2 - 128 * X ^ 3) * T ^ 2 + (-10 * X + 160 * X ^ 2 + 128 * X ^ 3) * T ^ 3 := by
  have hd : derivative ℚ (T ^ 2) = 2 * T ^ 1 * derivative ℚ T := by
    rw [Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.reduceSub, pow_one]
    try push_cast
    try ring
  rw [hd]
  have hm : (X ^ 0 * (1)) * ((-5 * X - 32 * X ^ 2 + 512 * X ^ 3 + 256 * X ^ 4) * (2 * T ^ 1 * derivative ℚ T) - ((56 * X + 128 * X ^ 2) + (-200 * X - 288 * X ^ 2) * T + (144 * X - 192 * X ^ 2 - 128 * X ^ 3) * T ^ 2 + (-10 * X + 160 * X ^ 2 + 128 * X ^ 3) * T ^ 3)) = 0 := by
    linear_combination (2 * T) * hB1 T G hT hG + (56 * X + 128 * X ^ 2) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_2
  linear_combination this

set_option maxHeartbeats 1600000 in
lemma hB3 (T G : PowerSeries ℚ) (hT : X * T ^ 4 = (1 - T) * (1 - 3 * T + T ^ 2)) (hG : G = T) : (-5 * X - 32 * X ^ 2 + 512 * X ^ 3 + 256 * X ^ 4) * derivative ℚ (T ^ 3) = (-15 + 240 * X + 192 * X ^ 2) + (60 - 876 * X - 576 * X ^ 2) * T + (-60 + 660 * X + 336 * X ^ 2) * T ^ 2 + (15 - 24 * X - 480 * X ^ 2 - 192 * X ^ 3) * T ^ 3 := by
  have hd : derivative ℚ (T ^ 3) = 3 * T ^ 2 * derivative ℚ T := by
    rw [Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.reduceSub, pow_one]
    try push_cast
    try ring
  rw [hd]
  have hm : (X ^ 0 * (1)) * ((-5 * X - 32 * X ^ 2 + 512 * X ^ 3 + 256 * X ^ 4) * (3 * T ^ 2 * derivative ℚ T) - ((-15 + 240 * X + 192 * X ^ 2) + (60 - 876 * X - 576 * X ^ 2) * T + (-60 + 660 * X + 336 * X ^ 2) * T ^ 2 + (15 - 24 * X - 480 * X ^ 2 - 192 * X ^ 3) * T ^ 3)) = 0 := by
    linear_combination (3 * T ^ 2) * hB1 T G hT hG + (-15 + 240 * X + 84 * X * T + 192 * X ^ 2 + 192 * X ^ 2 * T) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_3
  linear_combination this

set_option maxHeartbeats 1600000 in
lemma e0 (T G : PowerSeries ℚ) (hT : X * T ^ 4 = (1 - T) * (1 - 3 * T + T ^ 2)) (hG : G = T) : ((1) * G) = (0) + (1) * T + (0) * T ^ 2 + (0) * T ^ 3 := by
  have hm : (X ^ 0 * (1)) * (((1) * G) - ((0) + (1) * T + (0) * T ^ 2 + (0) * T ^ 3)) = 0 := by
    linear_combination (1) * hG + (0) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_f
  linear_combination this

set_option maxHeartbeats 1600000 in
lemma e1 (T G : PowerSeries ℚ) (hT : X * T ^ 4 = (1 - T) * (1 - 3 * T + T ^ 2)) (hG : G = T) : ((-5 * X - 32 * X ^ 2 + 512 * X ^ 3 + 256 * X ^ 4) * derivative ℚ ((1) * G)) = (12 * X + 112 * X ^ 2) + (-40 * X - 352 * X ^ 2 - 64 * X ^ 3) * T + (23 * X + 144 * X ^ 2 + 64 * X ^ 3) * T ^ 2 + (28 * X ^ 2 + 64 * X ^ 3) * T ^ 3 := by
  have h := modk_d T (T ^ 2) (T ^ 3) ((1) * G) (-5 * X - 32 * X ^ 2 + 512 * X ^ 3 + 256 * X ^ 4) (0) (1) (0) (0) (0) (0) (0) (0) (12 * X + 112 * X ^ 2) (-40 * X - 352 * X ^ 2 - 64 * X ^ 3) (23 * X + 144 * X ^ 2 + 64 * X ^ 3) (28 * X ^ 2 + 64 * X ^ 3) (56 * X + 128 * X ^ 2) (-200 * X - 288 * X ^ 2) (144 * X - 192 * X ^ 2 - 128 * X ^ 3) (-10 * X + 160 * X ^ 2 + 128 * X ^ 3) (-15 + 240 * X + 192 * X ^ 2) (60 - 876 * X - 576 * X ^ 2) (-60 + 660 * X + 336 * X ^ 2) (15 - 24 * X - 480 * X ^ 2 - 192 * X ^ 3)
    dl6 dl7 dl6 dl6 (hB1 T G hT hG) (hB2 T G hT hG) (hB3 T G hT hG) (e0 T G hT hG)
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma e2 (T G : PowerSeries ℚ) (hT : X * T ^ 4 = (1 - T) * (1 - 3 * T + T ^ 2)) (hG : G = T) : ((-5 * X - 32 * X ^ 2 + 512 * X ^ 3 + 256 * X ^ 4) * derivative ℚ ((-5 * X - 32 * X ^ 2 + 512 * X ^ 3 + 256 * X ^ 4) * derivative ℚ ((1) * G))) = (-60 * X - 1116 * X ^ 2 + 7040 * X ^ 3 + 120320 * X ^ 4 + 70656 * X ^ 5) + (200 * X + 3480 * X ^ 2 - 24944 * X ^ 3 - 361984 * X ^ 4 - 288768 * X ^ 5 - 45056 * X ^ 6) * T + (-115 * X - 1464 * X ^ 2 + 18704 * X ^ 3 + 122752 * X ^ 4 + 131072 * X ^ 5 + 36864 * X ^ 6) * T ^ 2 + (-90 * X ^ 2 - 1344 * X ^ 3 + 20480 * X ^ 4 + 80896 * X ^ 5 + 40960 * X ^ 6) * T ^ 3 := by
  have h := modk_d T (T ^ 2) (T ^ 3) ((-5 * X - 32 * X ^ 2 + 512 * X ^ 3 + 256 * X ^ 4) * derivative ℚ ((1) * G)) (-5 * X - 32 * X ^ 2 + 512 * X ^ 3 + 256 * X ^ 4) (12 * X + 112 * X ^ 2) (-40 * X - 352 * X ^ 2 - 64 * X ^ 3) (23 * X + 144 * X ^ 2 + 64 * X ^ 3) (28 * X ^ 2 + 64 * X ^ 3) (12 + 224 * X) (-40 - 704 * X - 192 * X ^ 2) (23 + 288 * X + 192 * X ^ 2) (56 * X + 192 * X ^ 2) (12 * X + 112 * X ^ 2) (-40 * X - 352 * X ^ 2 - 64 * X ^ 3) (23 * X + 144 * X ^ 2 + 64 * X ^ 3) (28 * X ^ 2 + 64 * X ^ 3) (56 * X + 128 * X ^ 2) (-200 * X - 288 * X ^ 2) (144 * X - 192 * X ^ 2 - 128 * X ^ 3) (-10 * X + 160 * X ^ 2 + 128 * X ^ 3) (-15 + 240 * X + 192 * X ^ 2) (60 - 876 * X - 576 * X ^ 2) (-60 + 660 * X + 336 * X ^ 2) (15 - 24 * X - 480 * X ^ 2 - 192 * X ^ 3)
    dl8 dl9 dl10 dl11 (hB1 T G hT hG) (hB2 T G hT hG) (hB3 T G hT hG) (e1 T G hT hG)
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma e3 (T G : PowerSeries ℚ) (hT : X * T ^ 4 = (1 - T) * (1 - 3 * T + T ^ 2)) (hG : G = T) : ((-5 * X - 32 * X ^ 2 + 512 * X ^ 3 + 256 * X ^ 4) * derivative ℚ ((-5 * X - 32 * X ^ 2 + 512 * X ^ 3 + 256 * X ^ 4) * derivative ℚ ((-5 * X - 32 * X ^ 2 + 512 * X ^ 3 + 256 * X ^ 4) * derivative ℚ ((1) * G)))) = (300 * X + 10390 * X ^ 2 - 98880 * X ^ 3 - 3936960 * X ^ 4 - 1350912 * X ^ 5 + 242294784 * X ^ 6 + 315408384 * X ^ 7 + 97976320 * X ^ 8) + (-1000 * X - 31600 * X ^ 2 + 368360 * X ^ 3 + 12147840 * X ^ 4 - 2191872 * X ^ 5 - 714150912 * X ^ 6 - 1102249984 * X ^ 7 - 507904000 * X ^ 8 - 66322432 * X ^ 9) * T + (575 * X + 11760 * X ^ 2 - 304400 * X ^ 3 - 4995888 * X ^ 4 + 19779840 * X ^ 5 + 234046464 * X ^ 6 + 407023616 * X ^ 7 + 245956608 * X ^ 8 + 49020928 * X ^ 9) * T ^ 2 + (700 * X ^ 2 + 9760 * X ^ 3 - 315840 * X ^ 4 - 4267968 * X ^ 5 + 24830976 * X ^ 6 + 181518336 * X ^ 7 + 197115904 * X ^ 8 + 56885248 * X ^ 9) * T ^ 3 := by
  have h := modk_d T (T ^ 2) (T ^ 3) ((-5 * X - 32 * X ^ 2 + 512 * X ^ 3 + 256 * X ^ 4) * derivative ℚ ((-5 * X - 32 * X ^ 2 + 512 * X ^ 3 + 256 * X ^ 4) * derivative ℚ ((1) * G))) (-5 * X - 32 * X ^ 2 + 512 * X ^ 3 + 256 * X ^ 4) (-60 * X - 1116 * X ^ 2 + 7040 * X ^ 3 + 120320 * X ^ 4 + 70656 * X ^ 5) (200 * X + 3480 * X ^ 2 - 24944 * X ^ 3 - 361984 * X ^ 4 - 288768 * X ^ 5 - 45056 * X ^ 6) (-115 * X - 1464 * X ^ 2 + 18704 * X ^ 3 + 122752 * X ^ 4 + 131072 * X ^ 5 + 36864 * X ^ 6) (-90 * X ^ 2 - 1344 * X ^ 3 + 20480 * X ^ 4 + 80896 * X ^ 5 + 40960 * X ^ 6) (-60 - 2232 * X + 21120 * X ^ 2 + 481280 * X ^ 3 + 353280 * X ^ 4) (200 + 6960 * X - 74832 * X ^ 2 - 1447936 * X ^ 3 - 1443840 * X ^ 4 - 270336 * X ^ 5) (-115 - 2928 * X + 56112 * X ^ 2 + 491008 * X ^ 3 + 655360 * X ^ 4 + 221184 * X ^ 5) (-180 * X - 4032 * X ^ 2 + 81920 * X ^ 3 + 404480 * X ^ 4 + 245760 * X ^ 5) (12 * X + 112 * X ^ 2) (-40 * X - 352 * X ^ 2 - 64 * X ^ 3) (23 * X + 144 * X ^ 2 + 64 * X ^ 3) (28 * X ^ 2 + 64 * X ^ 3) (56 * X + 128 * X ^ 2) (-200 * X - 288 * X ^ 2) (144 * X - 192 * X ^ 2 - 128 * X ^ 3) (-10 * X + 160 * X ^ 2 + 128 * X ^ 3) (-15 + 240 * X + 192 * X ^ 2) (60 - 876 * X - 576 * X ^ 2) (-60 + 660 * X + 336 * X ^ 2) (15 - 24 * X - 480 * X ^ 2 - 192 * X ^ 3)
    dl12 dl13 dl14 dl15 (hB1 T G hT hG) (hB2 T G hT hG) (hB3 T G hT hG) (e2 T G hT hG)
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma hZ (T G : PowerSeries ℚ) (hT : X * T ^ 4 = (1 - T) * (1 - 3 * T + T ^ 2)) (hG : G = T) : (39600 - 95160 * X - 50688 * X ^ 2 - 111360 * X ^ 3 - 12288 * X ^ 4) * G + (-13920 + 357936 * X - 444720 * X ^ 2 - 3047424 * X ^ 3 - 2962944 * X ^ 4 - 417792 * X ^ 5) * derivative ℚ G + (-1725 - 13680 * X + 396576 * X ^ 2 - 339840 * X ^ 3 - 4976640 * X ^ 4 - 3895296 * X ^ 5 - 589824 * X ^ 6) * derivative ℚ (derivative ℚ G) + (-575 * X - 2240 * X ^ 2 + 79136 * X ^ 3 - 44800 * X ^ 4 - 1187840 * X ^ 5 - 827392 * X ^ 6 - 131072 * X ^ 7) * derivative ℚ (derivative ℚ (derivative ℚ G)) = 15330 - 42624 * X - 6336 * X ^ 2 - 3072 * X ^ 3 := by
  have h : (-9900000 * X ^ 5 - 166290000 * X ^ 6 + 2294208000 * X ^ 7 + 33739968000 * X ^ 8 - 260153978880 * X ^ 9 - 1893552095232 * X ^ 10 + 14054554730496 * X ^ 11 - 1791790940160 * X ^ 12 - 33744652075008 * X ^ 13 - 60974677622784 * X ^ 14 - 59492007936000 * X ^ 15 - 28913719836672 * X ^ 16 - 6210522710016 * X ^ 17 - 412316860416 * X ^ 18) * ((1) * G) + (28750 * X ^ 3 + 316000 * X ^ 4 - 11759200 * X ^ 5 - 75580000 * X ^ 6 + 899983360 * X ^ 7 + 413029376 * X ^ 8 + 26197164032 * X ^ 9 + 42576904192 * X ^ 10 - 1238154870784 * X ^ 11 - 2483260751872 * X ^ 12 - 1938103992320 * X ^ 13 - 682564255744 * X ^ 14 - 89120571392 * X ^ 15) * ((-5 * X - 32 * X ^ 2 + 512 * X ^ 3 + 256 * X ^ 4) * derivative ℚ ((1) * G)) + (-40800 * X ^ 4 + 1956480 * X ^ 5 + 16346880 * X ^ 6 - 297787392 * X ^ 7 - 341778432 * X ^ 8 + 5885853696 * X ^ 9 + 8373927936 * X ^ 10 + 3693084672 * X ^ 11 + 503316480 * X ^ 12) * ((-5 * X - 32 * X ^ 2 + 512 * X ^ 3 + 256 * X ^ 4) * derivative ℚ ((-5 * X - 32 * X ^ 2 + 512 * X ^ 3 + 256 * X ^ 4) * derivative ℚ ((1) * G))) + (-1150 * X ^ 3 - 4480 * X ^ 4 + 158272 * X ^ 5 - 89600 * X ^ 6 - 2375680 * X ^ 7 - 1654784 * X ^ 8 - 262144 * X ^ 9) * ((-5 * X - 32 * X ^ 2 + 512 * X ^ 3 + 256 * X ^ 4) * derivative ℚ ((-5 * X - 32 * X ^ 2 + 512 * X ^ 3 + 256 * X ^ 4) * derivative ℚ ((-5 * X - 32 * X ^ 2 + 512 * X ^ 3 + 256 * X ^ 4) * derivative ℚ ((1) * G)))) = -3832500 * X ^ 5 - 62928000 * X ^ 6 + 912585600 * X ^ 7 + 12721075200 * X ^ 8 - 105822683136 * X ^ 9 - 694055632896 * X ^ 10 + 5750740746240 * X ^ 11 - 2861127696384 * X ^ 12 - 14735521087488 * X ^ 13 - 11202415558656 * X ^ 14 - 3904125272064 * X ^ 15 - 831076171776 * X ^ 16 - 103079215104 * X ^ 17 := by
    linear_combination (-9900000 * X ^ 5 - 166290000 * X ^ 6 + 2294208000 * X ^ 7 + 33739968000 * X ^ 8 - 260153978880 * X ^ 9 - 1893552095232 * X ^ 10 + 14054554730496 * X ^ 11 - 1791790940160 * X ^ 12 - 33744652075008 * X ^ 13 - 60974677622784 * X ^ 14 - 59492007936000 * X ^ 15 - 28913719836672 * X ^ 16 - 6210522710016 * X ^ 17 - 412316860416 * X ^ 18) * e0 T G hT hG + (28750 * X ^ 3 + 316000 * X ^ 4 - 11759200 * X ^ 5 - 75580000 * X ^ 6 + 899983360 * X ^ 7 + 413029376 * X ^ 8 + 26197164032 * X ^ 9 + 42576904192 * X ^ 10 - 1238154870784 * X ^ 11 - 2483260751872 * X ^ 12 - 1938103992320 * X ^ 13 - 682564255744 * X ^ 14 - 89120571392 * X ^ 15) * e1 T G hT hG + (-40800 * X ^ 4 + 1956480 * X ^ 5 + 16346880 * X ^ 6 - 297787392 * X ^ 7 - 341778432 * X ^ 8 + 5885853696 * X ^ 9 + 8373927936 * X ^ 10 + 3693084672 * X ^ 11 + 503316480 * X ^ 12) * e2 T G hT hG + (-1150 * X ^ 3 - 4480 * X ^ 4 + 158272 * X ^ 5 - 89600 * X ^ 6 - 2375680 * X ^ 7 - 1654784 * X ^ 8 - 262144 * X ^ 9) * e3 T G hT hG
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, dOfNat, Derivation.map_natCast, Derivation.map_one_eq_zero,
    Nat.reduceSub, pow_one] at h
  have hm : (X ^ 5 * (-250 - 4800 * X + 46080 * X ^ 2 + 955904 * X ^ 3 - 4227072 * X ^ 4 - 56623104 * X ^ 5 + 216137728 * X ^ 6 + 390070272 * X ^ 7 + 201326592 * X ^ 8 + 33554432 * X ^ 9)) * ((39600 - 95160 * X - 50688 * X ^ 2 - 111360 * X ^ 3 - 12288 * X ^ 4) * G + (-13920 + 357936 * X - 444720 * X ^ 2 - 3047424 * X ^ 3 - 2962944 * X ^ 4 - 417792 * X ^ 5) * derivative ℚ G + (-1725 - 13680 * X + 396576 * X ^ 2 - 339840 * X ^ 3 - 4976640 * X ^ 4 - 3895296 * X ^ 5 - 589824 * X ^ 6) * derivative ℚ (derivative ℚ G) + (-575 * X - 2240 * X ^ 2 + 79136 * X ^ 3 - 44800 * X ^ 4 - 1187840 * X ^ 5 - 827392 * X ^ 6 - 131072 * X ^ 7) * derivative ℚ (derivative ℚ (derivative ℚ G)) - (15330 - 42624 * X - 6336 * X ^ 2 - 3072 * X ^ 3)) = 0 := by
    linear_combination h
  have := (mul_eq_zero.mp hm).resolve_left nz_c
  linear_combination this

set_option maxHeartbeats 1600000 in
lemma hT3 (T G : PowerSeries ℚ) (hT : X * T ^ 4 = (1 - T) * (1 - 3 * T + T ^ 2)) (hG : G = T) : (-141110640 * X ^ 3 - 218701272 * X ^ 4 + 52437120 * X ^ 5) * G + (49602528 * X ^ 3 - 5365534512 * X ^ 4 - 6069672768 * X ^ 5 + 3049528320 * X ^ 6) * derivative ℚ G + (6146865 * X ^ 3 + 446760480 * X ^ 4 - 13631578848 * X ^ 5 - 5256777696 * X ^ 6 + 7221742080 * X ^ 7) * derivative ℚ (derivative ℚ G) + (29125315 * X ^ 4 + 283783056 * X ^ 5 - 6638757376 * X ^ 6 + 888428032 * X ^ 7 + 3454566400 * X ^ 8) * derivative ℚ (derivative ℚ (derivative ℚ G)) + (6769090 * X ^ 5 + 35782496 * X ^ 6 - 741408768 * X ^ 7 + 425485824 * X ^ 8 + 386031616 * X ^ 9) * derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))) - (-54626922 * X ^ 3 + 4061664 * X ^ 4) = 0 := by
  have h0 := hZ T G hT hG
  have hp1 : (39600 - 95160 * X - 50688 * X ^ 2 - 111360 * X ^ 3 - 12288 * X ^ 4) * G + (-13920 + 357936 * X - 444720 * X ^ 2 - 3047424 * X ^ 3 - 2962944 * X ^ 4 - 417792 * X ^ 5) * derivative ℚ G + (-1725 - 13680 * X + 396576 * X ^ 2 - 339840 * X ^ 3 - 4976640 * X ^ 4 - 3895296 * X ^ 5 - 589824 * X ^ 6) * derivative ℚ (derivative ℚ G) + (-575 * X - 2240 * X ^ 2 + 79136 * X ^ 3 - 44800 * X ^ 4 - 1187840 * X ^ 5 - 827392 * X ^ 6 - 131072 * X ^ 7) * derivative ℚ (derivative ℚ (derivative ℚ G)) = 15330 - 42624 * X - 6336 * X ^ 2 - 3072 * X ^ 3 := by linear_combination h0
  have h1 := ord3_d G (39600 - 95160 * X - 50688 * X ^ 2 - 111360 * X ^ 3 - 12288 * X ^ 4) (-95160 - 101376 * X - 334080 * X ^ 2 - 49152 * X ^ 3) (-13920 + 357936 * X - 444720 * X ^ 2 - 3047424 * X ^ 3 - 2962944 * X ^ 4 - 417792 * X ^ 5) (357936 - 889440 * X - 9142272 * X ^ 2 - 11851776 * X ^ 3 - 2088960 * X ^ 4) (-1725 - 13680 * X + 396576 * X ^ 2 - 339840 * X ^ 3 - 4976640 * X ^ 4 - 3895296 * X ^ 5 - 589824 * X ^ 6) (-13680 + 793152 * X - 1019520 * X ^ 2 - 19906560 * X ^ 3 - 19476480 * X ^ 4 - 3538944 * X ^ 5) (-575 * X - 2240 * X ^ 2 + 79136 * X ^ 3 - 44800 * X ^ 4 - 1187840 * X ^ 5 - 827392 * X ^ 6 - 131072 * X ^ 7) (-575 - 4480 * X + 237408 * X ^ 2 - 179200 * X ^ 3 - 5939200 * X ^ 4 - 4964352 * X ^ 5 - 917504 * X ^ 6) (15330 - 42624 * X - 6336 * X ^ 2 - 3072 * X ^ 3) (-42624 - 12672 * X - 9216 * X ^ 2) dl1 dl2 dl3 dl4 dl5 hp1
  have hm : (X ^ 0 * (-115 + 288 * X + 2208 * X ^ 2 + 512 * X ^ 3)) * ((-141110640 * X ^ 3 - 218701272 * X ^ 4 + 52437120 * X ^ 5) * G + (49602528 * X ^ 3 - 5365534512 * X ^ 4 - 6069672768 * X ^ 5 + 3049528320 * X ^ 6) * derivative ℚ G + (6146865 * X ^ 3 + 446760480 * X ^ 4 - 13631578848 * X ^ 5 - 5256777696 * X ^ 6 + 7221742080 * X ^ 7) * derivative ℚ (derivative ℚ G) + (29125315 * X ^ 4 + 283783056 * X ^ 5 - 6638757376 * X ^ 6 + 888428032 * X ^ 7 + 3454566400 * X ^ 8) * derivative ℚ (derivative ℚ (derivative ℚ G)) + (6769090 * X ^ 5 + 35782496 * X ^ 6 - 741408768 * X ^ 7 + 425485824 * X ^ 8 + 386031616 * X ^ 9) * derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))) - (-54626922 * X ^ 3 + 4061664 * X ^ 4)) = 0 := by
    linear_combination (409791 * X ^ 3 + 3846864 * X ^ 4) * h0 + (1353818 * X ^ 4 - 1507936 * X ^ 5) * h1
  exact (mul_eq_zero.mp hm).resolve_left nz_g

set_option maxHeartbeats 1600000 in
lemma hTC (T G : PowerSeries ℚ) (hT : X * T ^ 4 = (1 - T) * (1 - 3 * T + T ^ 2)) (hG : G = T) : C (-141110640 : ℚ) * (X ^ 3 * (G)) + C (-218701272 : ℚ) * (X ^ 4 * (G)) + C (52437120 : ℚ) * (X ^ 5 * (G)) + C (11489225 : ℚ) * (X ^ 1 * (X * derivative ℚ G)) + C (-44286816 : ℚ) * (X ^ 2 * (X * derivative ℚ G)) + C (-563017808 : ℚ) * (X ^ 3 * (X * derivative ℚ G)) + C (-1588953952 : ℚ) * (X ^ 4 * (X * derivative ℚ G)) + C (420729344 : ℚ) * (X ^ 5 * (X * derivative ℚ G)) + C (-6769090 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) + C (-10981232 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) + C (-1870803168 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ G))) + C (-3241717728 : ℚ) * (X ^ 4 * (X * derivative ℚ (X * derivative ℚ G))) + C (1104390656 : ℚ) * (X ^ 5 * (X * derivative ℚ (X * derivative ℚ G))) + C (-11489225 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (69088080 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (-2190304768 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (-1664486912 : ℚ) * (X ^ 4 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (1138376704 : ℚ) * (X ^ 5 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (6769090 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) + C (35782496 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) + C (-741408768 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) + C (425485824 : ℚ) * (X ^ 4 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) + C (386031616 : ℚ) * (X ^ 5 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) - (C (-54626922 : ℚ) * X ^ 3 + C (4061664 : ℚ) * X ^ 4) = 0 := by
  have h := hT3 T G hT hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h + (-6769090 * X - 10981232 * X ^ 2 - 1870803168 * X ^ 3 - 3241717728 * X ^ 4 + 1104390656 * X ^ 5) * theta2 G + (-11489225 * X + 69088080 * X ^ 2 - 2190304768 * X ^ 3 - 1664486912 * X ^ 4 + 1138376704 * X ^ 5) * theta3 G + (6769090 * X + 35782496 * X ^ 2 - 741408768 * X ^ 3 + 425485824 * X ^ 4 + 386031616 * X ^ 5) * theta4 G

set_option maxHeartbeats 1600000 in
lemma hrec (T G : PowerSeries ℚ) (hT : X * T ^ 4 = (1 - T) * (1 - 3 * T + T ^ 2)) (hG : G = T) (N : ℕ) : ((-36516630) * ((N : ℚ) + 6) ^ 1 + (68313125) * ((N : ℚ) + 6) ^ 2 + (-38565585) * ((N : ℚ) + 6) ^ 3 + (6769090) * ((N : ℚ) + 6) ^ 4) * coeff (N + 5) G + ((64464000) * ((N : ℚ) + 6) ^ 0 + (-316344800) * ((N : ℚ) + 6) ^ 1 + (433270192) * ((N : ℚ) + 6) ^ 2 + (-217171888) * ((N : ℚ) + 6) ^ 3 + (35782496) * ((N : ℚ) + 6) ^ 4) * coeff (N + 4) G + ((-16205167200) * ((N : ℚ) + 6) ^ 0 + (31595719408) * ((N : ℚ) + 6) ^ 1 + (-22194133728) * ((N : ℚ) + 6) ^ 2 + (6706600448) * ((N : ℚ) + 6) ^ 3 + (-741408768) * ((N : ℚ) + 6) ^ 4) * coeff (N + 3) G + ((169721164200) * ((N : ℚ) + 6) ^ 0 + (-164474954848) * ((N : ℚ) + 6) ^ 1 + (57578764320) * ((N : ℚ) + 6) ^ 2 + (-8472260096) * ((N : ℚ) + 6) ^ 3 + (425485824) * ((N : ℚ) + 6) ^ 4) * coeff (N + 2) G + ((124531228800) * ((N : ℚ) + 6) ^ 0 + (-118260732416) * ((N : ℚ) + 6) ^ 1 + (41933482496) * ((N : ℚ) + 6) ^ 2 + (-6582255616) * ((N : ℚ) + 6) ^ 3 + (386031616) * ((N : ℚ) + 6) ^ 4) * coeff (N + 1) G = 0 := by
  have h := congrArg (coeff (N + 6)) (hTC T G hT hG)
  have e3_0 : coeff (N + 6) (X ^ 3 * (G)) = ((N : ℚ) + 3) ^ 0 * coeff (N + 3) G := by
    rw [show N + 6 = N + 3 + 3 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e4_0 : coeff (N + 6) (X ^ 4 * (G)) = ((N : ℚ) + 2) ^ 0 * coeff (N + 2) G := by
    rw [show N + 6 = N + 2 + 4 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e5_0 : coeff (N + 6) (X ^ 5 * (G)) = ((N : ℚ) + 1) ^ 0 * coeff (N + 1) G := by
    rw [show N + 6 = N + 1 + 5 from rfl, coeff_X_pow_mul]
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
  have e1_4 : coeff (N + 6) (X ^ 1 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) = ((N : ℚ) + 5) ^ 4 * coeff (N + 5) G := by
    rw [show N + 6 = N + 5 + 1 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e2_4 : coeff (N + 6) (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) = ((N : ℚ) + 4) ^ 4 * coeff (N + 4) G := by
    rw [show N + 6 = N + 4 + 2 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e3_4 : coeff (N + 6) (X ^ 3 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) = ((N : ℚ) + 3) ^ 4 * coeff (N + 3) G := by
    rw [show N + 6 = N + 3 + 3 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e4_4 : coeff (N + 6) (X ^ 4 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) = ((N : ℚ) + 2) ^ 4 * coeff (N + 2) G := by
    rw [show N + 6 = N + 2 + 4 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e5_4 : coeff (N + 6) (X ^ 5 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))))) = ((N : ℚ) + 1) ^ 4 * coeff (N + 1) G := by
    rw [show N + 6 = N + 1 + 5 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have s3 : coeff (N + 6) (X ^ 3 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s4 : coeff (N + 6) (X ^ 4 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [map_add, map_sub, coeff_C_mul, e3_0, e4_0, e5_0, e1_1, e2_1, e3_1, e4_1, e5_1, e1_2, e2_2, e3_2, e4_2, e5_2, e1_3, e2_3, e3_3, e4_3, e5_3, e1_4, e2_4, e3_4, e4_4, e5_4, s3, s4, map_zero, mul_zero, sub_zero, add_zero] at h
  linear_combination h

end OMA.P045743

theorem OMA.solution : type_of% @OMA.S_oeis_a045743.main := by
  intro G _ hT n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 6 := ⟨n - 6, by omega⟩
  have h := OMA.P045743.hrec G G hT rfl N
  have t1 : N + 6 - 1 = N + 5 := by omega
  have t2 : N + 6 - 2 = N + 4 := by omega
  have t3 : N + 6 - 3 = N + 3 := by omega
  have t4 : N + 6 - 4 = N + 2 := by omega
  have t5 : N + 6 - 5 = N + 1 := by omega
  simp only [t1, t2, t3, t4, t5]
  push_cast
  linear_combination h
