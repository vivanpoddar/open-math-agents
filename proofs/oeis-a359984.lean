import OMAStatements.S_oeis_a359984
import Mathlib

namespace OMA.P359984

open PowerSeries

set_option maxHeartbeats 1600000 in
lemma dOfNat (m : ℕ) [m.AtLeastTwo] : derivative ℚ (ofNat(m) : PowerSeries ℚ) = 0 := by
  rw [← Nat.cast_ofNat (R := PowerSeries ℚ)]
  exact Derivation.map_natCast _ _

set_option maxHeartbeats 1600000 in
lemma modk_d (B1 B2 Q K a b c a' b' c' m10 m11 m12 m20 m21 m22 : PowerSeries ℚ)
    (ha : derivative ℚ a = a') (hb : derivative ℚ b = b') (hc : derivative ℚ c = c')
    (h1 : K * derivative ℚ B1 = m10 + m11 * B1 + m12 * B2) (h2 : K * derivative ℚ B2 = m20 + m21 * B1 + m22 * B2)
    (e : Q = a + b * B1 + c * B2) :
    K * derivative ℚ Q = (a' * K + b * m10 + c * m20) + (b' * K + b * m11 + c * m21) * B1 + (c' * K + b * m12 + c * m22) * B2 := by
  have h := congrArg (derivative ℚ) e
  simp only [map_add, Derivation.leibniz, smul_eq_mul] at h
  rw [ha, hb, hc] at h
  linear_combination K * h + b * h1 + c * h2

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
lemma dl0 : derivative ℚ (-4 * X + 40 * X ^ 2 + 208 * X ^ 3 + 644 * X ^ 4 + 727 * X ^ 5 + 247 * X ^ 6 : PowerSeries ℚ) = -4 + 80 * X + 624 * X ^ 2 + 2576 * X ^ 3 + 3635 * X ^ 4 + 1482 * X ^ 5 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl1 : derivative ℚ (1 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl2 : derivative ℚ (X : PowerSeries ℚ) = 1 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl3 : derivative ℚ (-3 * X ^ 2 : PowerSeries ℚ) = -6 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl4 : derivative ℚ (-4 * X + 38 * X ^ 2 + 142 * X ^ 3 - 134 * X ^ 4 : PowerSeries ℚ) = -4 + 76 * X + 426 * X ^ 2 - 536 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl5 : derivative ℚ (-6 * X ^ 2 + 98 * X ^ 3 + 970 * X ^ 4 + 632 * X ^ 5 : PowerSeries ℚ) = -12 * X + 294 * X ^ 2 + 3880 * X ^ 3 + 3160 * X ^ 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl6 : derivative ℚ (12 * X ^ 4 - 1191 * X ^ 5 - 501 * X ^ 6 : PowerSeries ℚ) = 48 * X ^ 3 - 5955 * X ^ 4 - 3006 * X ^ 5 := by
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
lemma nz_cu : (-4 + 36 * X + 248 * X ^ 2 + 852 * X ^ 3 + 1371 * X ^ 4 + 974 * X ^ 5 + 247 * X ^ 6 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

set_option maxHeartbeats 1600000 in
lemma nz_c : (X ^ 2 * (-4 + 36 * X + 248 * X ^ 2 + 852 * X ^ 3 + 1371 * X ^ 4 + 974 * X ^ 5 + 247 * X ^ 6) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_cu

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
lemma hB1 (T G : PowerSeries ℚ) (hT : T = 1 + (4 * X + X ^ 2) * T ^ 2 - 3 * X ^ 2 * (1 + X) * T ^ 3) (hG : G = 1 + X ^ 2 * T ^ 2 - 3 * X ^ 3 * T ^ 3) : (-4 * X + 40 * X ^ 2 + 208 * X ^ 3 + 644 * X ^ 4 + 727 * X ^ 5 + 247 * X ^ 6) * derivative ℚ T = (-4 - 34 * X - 122 * X ^ 2 - 92 * X ^ 3) + (4 + 2 * X - 50 * X ^ 2 - 448 * X ^ 3 - 647 * X ^ 4 - 247 * X ^ 5) * T + (-36 * X ^ 2 - 168 * X ^ 3 - 111 * X ^ 4 + 21 * X ^ 5) * T ^ 2 := by
  have h := congrArg (derivative ℚ) hT
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, dOfNat, Derivation.map_natCast, Derivation.map_one_eq_zero,
    Nat.reduceSub, pow_one] at h
  have hm : (X ^ 0 * (1)) * ((-4 * X + 40 * X ^ 2 + 208 * X ^ 3 + 644 * X ^ 4 + 727 * X ^ 5 + 247 * X ^ 6) * derivative ℚ T - ((-4 - 34 * X - 122 * X ^ 2 - 92 * X ^ 3) + (4 + 2 * X - 50 * X ^ 2 - 448 * X ^ 3 - 647 * X ^ 4 - 247 * X ^ 5) * T + (-36 * X ^ 2 - 168 * X ^ 3 - 111 * X ^ 4 + 21 * X ^ 5) * T ^ 2)) = 0 := by
    linear_combination (-4 * X - 36 * X ^ 2 + 44 * X ^ 2 * T - 78 * X ^ 3 + 116 * X ^ 3 * T - 42 * X ^ 3 * T ^ 2 - 55 * X ^ 4 + 237 * X ^ 4 * T - 78 * X ^ 4 * T ^ 2 - 9 * X ^ 5 + 248 * X ^ 5 * T - 36 * X ^ 5 * T ^ 2 + 83 * X ^ 6 * T - 6 * X ^ 6 * T ^ 2 - 6 * X ^ 7 * T ^ 2) * h + (-4 - 34 * X - 32 * X * T - 122 * X ^ 2 - 76 * X ^ 2 * derivative ℚ T - 172 * X ^ 2 * T + 84 * X ^ 2 * T ^ 2 - 92 * X ^ 3 - 286 * X ^ 3 * derivative ℚ T - 540 * X ^ 3 * T + 126 * X ^ 3 * T * derivative ℚ T + 198 * X ^ 3 * T ^ 2 - 699 * X ^ 4 * derivative ℚ T - 647 * X ^ 4 * T + 234 * X ^ 4 * T * derivative ℚ T + 108 * X ^ 4 * T ^ 2 - 736 * X ^ 5 * derivative ℚ T - 247 * X ^ 5 * T + 108 * X ^ 5 * T * derivative ℚ T + 12 * X ^ 5 * T ^ 2 - 247 * X ^ 6 * derivative ℚ T + 18 * X ^ 6 * T * derivative ℚ T + 18 * X ^ 6 * T ^ 2 + 18 * X ^ 7 * T * derivative ℚ T) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_w
  linear_combination this

set_option maxHeartbeats 1600000 in
lemma hB2 (T G : PowerSeries ℚ) (hT : T = 1 + (4 * X + X ^ 2) * T ^ 2 - 3 * X ^ 2 * (1 + X) * T ^ 3) (hG : G = 1 + X ^ 2 * T ^ 2 - 3 * X ^ 3 * T ^ 3) : (-4 * X + 40 * X ^ 2 + 208 * X ^ 3 + 644 * X ^ 4 + 727 * X ^ 5 + 247 * X ^ 6) * derivative ℚ (T ^ 2) = (-24 - 88 * X + 14 * X ^ 2) + (16 + 20 * X - 258 * X ^ 2 - 184 * X ^ 3) * T + (8 - 92 * X - 476 * X ^ 2 - 928 * X ^ 3 - 1280 * X ^ 4 - 494 * X ^ 5) * T ^ 2 := by
  have hd : derivative ℚ (T ^ 2) = 2 * T ^ 1 * derivative ℚ T := by
    rw [Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.reduceSub, pow_one]
    try push_cast
    try ring
  rw [hd]
  have hm : (X ^ 0 * (1)) * ((-4 * X + 40 * X ^ 2 + 208 * X ^ 3 + 644 * X ^ 4 + 727 * X ^ 5 + 247 * X ^ 6) * (2 * T ^ 1 * derivative ℚ T) - ((-24 - 88 * X + 14 * X ^ 2) + (16 + 20 * X - 258 * X ^ 2 - 184 * X ^ 3) * T + (8 - 92 * X - 476 * X ^ 2 - 928 * X ^ 3 - 1280 * X ^ 4 - 494 * X ^ 5) * T ^ 2)) = 0 := by
    linear_combination (2 * T) * hB1 T G hT hG + (-24 - 88 * X + 14 * X ^ 2) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_2
  linear_combination this

set_option maxHeartbeats 1600000 in
lemma e0 (T G : PowerSeries ℚ) (hT : T = 1 + (4 * X + X ^ 2) * T ^ 2 - 3 * X ^ 2 * (1 + X) * T ^ 3) (hG : G = 1 + X ^ 2 * T ^ 2 - 3 * X ^ 3 * T ^ 3) : ((1 + X) * G) = (1) + (X) * T + (-3 * X ^ 2) * T ^ 2 := by
  have hm : (X ^ 0 * (1)) * (((1 + X) * G) - ((1) + (X) * T + (-3 * X ^ 2) * T ^ 2)) = 0 := by
    linear_combination (1 + X) * hG + (-X) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_f
  linear_combination this

set_option maxHeartbeats 1600000 in
lemma e1 (T G : PowerSeries ℚ) (hT : T = 1 + (4 * X + X ^ 2) * T ^ 2 - 3 * X ^ 2 * (1 + X) * T ^ 3) (hG : G = 1 + X ^ 2 * T ^ 2 - 3 * X ^ 3 * T ^ 3) : ((-4 * X + 40 * X ^ 2 + 208 * X ^ 3 + 644 * X ^ 4 + 727 * X ^ 5 + 247 * X ^ 6) * derivative ℚ ((1 + X) * G)) = (-4 * X + 38 * X ^ 2 + 142 * X ^ 3 - 134 * X ^ 4) + (-6 * X ^ 2 + 98 * X ^ 3 + 970 * X ^ 4 + 632 * X ^ 5) * T + (12 * X ^ 4 - 1191 * X ^ 5 - 501 * X ^ 6) * T ^ 2 := by
  have h := modk_d T (T ^ 2) ((1 + X) * G) (-4 * X + 40 * X ^ 2 + 208 * X ^ 3 + 644 * X ^ 4 + 727 * X ^ 5 + 247 * X ^ 6) (1) (X) (-3 * X ^ 2) (0) (1) (-6 * X) (-4 - 34 * X - 122 * X ^ 2 - 92 * X ^ 3) (4 + 2 * X - 50 * X ^ 2 - 448 * X ^ 3 - 647 * X ^ 4 - 247 * X ^ 5) (-36 * X ^ 2 - 168 * X ^ 3 - 111 * X ^ 4 + 21 * X ^ 5) (-24 - 88 * X + 14 * X ^ 2) (16 + 20 * X - 258 * X ^ 2 - 184 * X ^ 3) (8 - 92 * X - 476 * X ^ 2 - 928 * X ^ 3 - 1280 * X ^ 4 - 494 * X ^ 5)
    dl1 dl2 dl3 (hB1 T G hT hG) (hB2 T G hT hG) (e0 T G hT hG)
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma e2 (T G : PowerSeries ℚ) (hT : T = 1 + (4 * X + X ^ 2) * T ^ 2 - 3 * X ^ 2 * (1 + X) * T ^ 3) (hG : G = 1 + X ^ 2 * T ^ 2 - 3 * X ^ 3 * T ^ 3) : ((-4 * X + 40 * X ^ 2 + 208 * X ^ 3 + 644 * X ^ 4 + 727 * X ^ 5 + 247 * X ^ 6) * derivative ℚ ((-4 * X + 40 * X ^ 2 + 208 * X ^ 3 + 644 * X ^ 4 + 727 * X ^ 5 + 247 * X ^ 6) * derivative ℚ ((1 + X) * G))) = (16 * X - 440 * X ^ 2 + 316 * X ^ 3 + 25648 * X ^ 4 + 93820 * X ^ 5 + 185276 * X ^ 6 - 155640 * X ^ 7 - 349608 * X ^ 8 - 132392 * X ^ 9) + (24 * X ^ 2 - 1276 * X ^ 3 - 1688 * X ^ 4 + 179424 * X ^ 5 + 991862 * X ^ 6 + 3133740 * X ^ 7 + 4341888 * X ^ 8 + 2699370 * X ^ 9 + 624416 * X ^ 10) * T + (120 * X ^ 4 + 12588 * X ^ 5 - 167058 * X ^ 6 - 922812 * X ^ 7 - 3308796 * X ^ 8 - 4319595 * X ^ 9 - 2413341 * X ^ 10 - 494988 * X ^ 11) * T ^ 2 := by
  have h := modk_d T (T ^ 2) ((-4 * X + 40 * X ^ 2 + 208 * X ^ 3 + 644 * X ^ 4 + 727 * X ^ 5 + 247 * X ^ 6) * derivative ℚ ((1 + X) * G)) (-4 * X + 40 * X ^ 2 + 208 * X ^ 3 + 644 * X ^ 4 + 727 * X ^ 5 + 247 * X ^ 6) (-4 * X + 38 * X ^ 2 + 142 * X ^ 3 - 134 * X ^ 4) (-6 * X ^ 2 + 98 * X ^ 3 + 970 * X ^ 4 + 632 * X ^ 5) (12 * X ^ 4 - 1191 * X ^ 5 - 501 * X ^ 6) (-4 + 76 * X + 426 * X ^ 2 - 536 * X ^ 3) (-12 * X + 294 * X ^ 2 + 3880 * X ^ 3 + 3160 * X ^ 4) (48 * X ^ 3 - 5955 * X ^ 4 - 3006 * X ^ 5) (-4 - 34 * X - 122 * X ^ 2 - 92 * X ^ 3) (4 + 2 * X - 50 * X ^ 2 - 448 * X ^ 3 - 647 * X ^ 4 - 247 * X ^ 5) (-36 * X ^ 2 - 168 * X ^ 3 - 111 * X ^ 4 + 21 * X ^ 5) (-24 - 88 * X + 14 * X ^ 2) (16 + 20 * X - 258 * X ^ 2 - 184 * X ^ 3) (8 - 92 * X - 476 * X ^ 2 - 928 * X ^ 3 - 1280 * X ^ 4 - 494 * X ^ 5)
    dl4 dl5 dl6 (hB1 T G hT hG) (hB2 T G hT hG) (e1 T G hT hG)
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma hZ (T G : PowerSeries ℚ) (hT : T = 1 + (4 * X + X ^ 2) * T ^ 2 - 3 * X ^ 2 * (1 + X) * T ^ 3) (hG : G = 1 + X ^ 2 * T ^ 2 - 3 * X ^ 3 * T ^ 3) : (144 + 444 * X - 24972 * X ^ 2 + 17428 * X ^ 3 + 61706 * X ^ 4 + 76570 * X ^ 5) * G + (132 - 708 * X - 9006 * X ^ 2 + 17618 * X ^ 3 + 122748 * X ^ 4 + 304860 * X ^ 5 + 153140 * X ^ 6) * derivative ℚ G + (8 - 224 * X + 404 * X ^ 2 + 12400 * X ^ 3 + 53970 * X ^ 4 + 125498 * X ^ 5 + 121577 * X ^ 6 + 38285 * X ^ 7) * derivative ℚ (derivative ℚ G) = 160 + 500 * X - 26336 * X ^ 2 := by
  have h : (-112 * X ^ 2 - 2096 * X ^ 3 + 98200 * X ^ 4 - 470576 * X ^ 5 - 2165812 * X ^ 6 - 5107360 * X ^ 7 + 2386802 * X ^ 8 + 19179442 * X ^ 9 + 10077106 * X ^ 10) * ((1 + X) * G) + (-8 + 420 * X - 1256 * X ^ 2 - 39990 * X ^ 3 - 188096 * X ^ 4 - 488840 * X ^ 5 - 478501 * X ^ 6 - 153140 * X ^ 7) * ((-4 * X + 40 * X ^ 2 + 208 * X ^ 3 + 644 * X ^ 4 + 727 * X ^ 5 + 247 * X ^ 6) * derivative ℚ ((1 + X) * G)) + (-2 + 36 * X + 155 * X ^ 2) * ((-4 * X + 40 * X ^ 2 + 208 * X ^ 3 + 644 * X ^ 4 + 727 * X ^ 5 + 247 * X ^ 6) * derivative ℚ ((-4 * X + 40 * X ^ 2 + 208 * X ^ 3 + 644 * X ^ 4 + 727 * X ^ 5 + 247 * X ^ 6) * derivative ℚ ((1 + X) * G))) = -640 * X ^ 2 + 3760 * X ^ 3 + 163024 * X ^ 4 - 687776 * X ^ 5 - 5885968 * X ^ 6 - 21596932 * X ^ 7 - 35580136 * X ^ 8 - 25527764 * X ^ 9 - 6504992 * X ^ 10 := by
    linear_combination (-112 * X ^ 2 - 2096 * X ^ 3 + 98200 * X ^ 4 - 470576 * X ^ 5 - 2165812 * X ^ 6 - 5107360 * X ^ 7 + 2386802 * X ^ 8 + 19179442 * X ^ 9 + 10077106 * X ^ 10) * e0 T G hT hG + (-8 + 420 * X - 1256 * X ^ 2 - 39990 * X ^ 3 - 188096 * X ^ 4 - 488840 * X ^ 5 - 478501 * X ^ 6 - 153140 * X ^ 7) * e1 T G hT hG + (-2 + 36 * X + 155 * X ^ 2) * e2 T G hT hG
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, dOfNat, Derivation.map_natCast, Derivation.map_one_eq_zero,
    Nat.reduceSub, pow_one] at h
  have hm : (X ^ 2 * (-4 + 36 * X + 248 * X ^ 2 + 852 * X ^ 3 + 1371 * X ^ 4 + 974 * X ^ 5 + 247 * X ^ 6)) * ((144 + 444 * X - 24972 * X ^ 2 + 17428 * X ^ 3 + 61706 * X ^ 4 + 76570 * X ^ 5) * G + (132 - 708 * X - 9006 * X ^ 2 + 17618 * X ^ 3 + 122748 * X ^ 4 + 304860 * X ^ 5 + 153140 * X ^ 6) * derivative ℚ G + (8 - 224 * X + 404 * X ^ 2 + 12400 * X ^ 3 + 53970 * X ^ 4 + 125498 * X ^ 5 + 121577 * X ^ 6 + 38285 * X ^ 7) * derivative ℚ (derivative ℚ G) - (160 + 500 * X - 26336 * X ^ 2)) = 0 := by
    linear_combination h
  have := (mul_eq_zero.mp hm).resolve_left nz_c
  linear_combination this

set_option maxHeartbeats 1600000 in
lemma hT3 (T G : PowerSeries ℚ) (hT : T = 1 + (4 * X + X ^ 2) * T ^ 2 - 3 * X ^ 2 * (1 + X) * T ^ 3) (hG : G = 1 + X ^ 2 * T ^ 2 - 3 * X ^ 3 * T ^ 3) : (144 * X ^ 2 + 444 * X ^ 3 - 24972 * X ^ 4 + 17428 * X ^ 5 + 61706 * X ^ 6 + 76570 * X ^ 7) * G + (132 * X ^ 2 - 708 * X ^ 3 - 9006 * X ^ 4 + 17618 * X ^ 5 + 122748 * X ^ 6 + 304860 * X ^ 7 + 153140 * X ^ 8) * derivative ℚ G + (8 * X ^ 2 - 224 * X ^ 3 + 404 * X ^ 4 + 12400 * X ^ 5 + 53970 * X ^ 6 + 125498 * X ^ 7 + 121577 * X ^ 8 + 38285 * X ^ 9) * derivative ℚ (derivative ℚ G) - (160 * X ^ 2 + 500 * X ^ 3 - 26336 * X ^ 4) = 0 := by
  have h0 := hZ T G hT hG
  have hm : (X ^ 0 * (1)) * ((144 * X ^ 2 + 444 * X ^ 3 - 24972 * X ^ 4 + 17428 * X ^ 5 + 61706 * X ^ 6 + 76570 * X ^ 7) * G + (132 * X ^ 2 - 708 * X ^ 3 - 9006 * X ^ 4 + 17618 * X ^ 5 + 122748 * X ^ 6 + 304860 * X ^ 7 + 153140 * X ^ 8) * derivative ℚ G + (8 * X ^ 2 - 224 * X ^ 3 + 404 * X ^ 4 + 12400 * X ^ 5 + 53970 * X ^ 6 + 125498 * X ^ 7 + 121577 * X ^ 8 + 38285 * X ^ 9) * derivative ℚ (derivative ℚ G) - (160 * X ^ 2 + 500 * X ^ 3 - 26336 * X ^ 4)) = 0 := by
    linear_combination (X ^ 2) * h0
  exact (mul_eq_zero.mp hm).resolve_left nz_g

set_option maxHeartbeats 1600000 in
lemma hTC (T G : PowerSeries ℚ) (hT : T = 1 + (4 * X + X ^ 2) * T ^ 2 - 3 * X ^ 2 * (1 + X) * T ^ 3) (hG : G = 1 + X ^ 2 * T ^ 2 - 3 * X ^ 3 * T ^ 3) : C (144 : ℚ) * (X ^ 2 * (G)) + C (444 : ℚ) * (X ^ 3 * (G)) + C (-24972 : ℚ) * (X ^ 4 * (G)) + C (17428 : ℚ) * (X ^ 5 * (G)) + C (61706 : ℚ) * (X ^ 6 * (G)) + C (76570 : ℚ) * (X ^ 7 * (G)) + C (-8 : ℚ) * (X ^ 0 * (X * derivative ℚ G)) + C (356 : ℚ) * (X ^ 1 * (X * derivative ℚ G)) + C (-1112 : ℚ) * (X ^ 2 * (X * derivative ℚ G)) + C (-21406 : ℚ) * (X ^ 3 * (X * derivative ℚ G)) + C (-36352 : ℚ) * (X ^ 4 * (X * derivative ℚ G)) + C (-2750 : ℚ) * (X ^ 5 * (X * derivative ℚ G)) + C (183283 : ℚ) * (X ^ 6 * (X * derivative ℚ G)) + C (114855 : ℚ) * (X ^ 7 * (X * derivative ℚ G)) + C (8 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) + C (-224 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) + C (404 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) + C (12400 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ G))) + C (53970 : ℚ) * (X ^ 4 * (X * derivative ℚ (X * derivative ℚ G))) + C (125498 : ℚ) * (X ^ 5 * (X * derivative ℚ (X * derivative ℚ G))) + C (121577 : ℚ) * (X ^ 6 * (X * derivative ℚ (X * derivative ℚ G))) + C (38285 : ℚ) * (X ^ 7 * (X * derivative ℚ (X * derivative ℚ G))) - (C (160 : ℚ) * X ^ 2 + C (500 : ℚ) * X ^ 3 + C (-26336 : ℚ) * X ^ 4) = 0 := by
  have h := hT3 T G hT hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h + (8 - 224 * X + 404 * X ^ 2 + 12400 * X ^ 3 + 53970 * X ^ 4 + 125498 * X ^ 5 + 121577 * X ^ 6 + 38285 * X ^ 7) * theta2 G

set_option maxHeartbeats 1600000 in
lemma hrec (T G : PowerSeries ℚ) (hT : T = 1 + (4 * X + X ^ 2) * T ^ 2 - 3 * X ^ 2 * (1 + X) * T ^ 3) (hG : G = 1 + X ^ 2 * T ^ 2 - 3 * X ^ 3 * T ^ 3) (N : ℕ) : ((-8) * ((N : ℚ) + 7) ^ 1 + (8) * ((N : ℚ) + 7) ^ 2) * coeff (N + 7) G + ((-580) * ((N : ℚ) + 7) ^ 0 + (804) * ((N : ℚ) + 7) ^ 1 + (-224) * ((N : ℚ) + 7) ^ 2) * coeff (N + 6) G + ((3984) * ((N : ℚ) + 7) ^ 0 + (-2728) * ((N : ℚ) + 7) ^ 1 + (404) * ((N : ℚ) + 7) ^ 2) * coeff (N + 5) G + ((176262) * ((N : ℚ) + 7) ^ 0 + (-95806) * ((N : ℚ) + 7) ^ 1 + (12400) * ((N : ℚ) + 7) ^ 2) * coeff (N + 4) G + ((983956) * ((N : ℚ) + 7) ^ 0 + (-468112) * ((N : ℚ) + 7) ^ 1 + (53970) * ((N : ℚ) + 7) ^ 2) * coeff (N + 3) G + ((3168628) * ((N : ℚ) + 7) ^ 0 + (-1257730) * ((N : ℚ) + 7) ^ 1 + (125498) * ((N : ℚ) + 7) ^ 2) * coeff (N + 2) G + ((3338780) * ((N : ℚ) + 7) ^ 0 + (-1275641) * ((N : ℚ) + 7) ^ 1 + (121577) * ((N : ℚ) + 7) ^ 2) * coeff (N + 1) G + ((1148550) * ((N : ℚ) + 7) ^ 0 + (-421135) * ((N : ℚ) + 7) ^ 1 + (38285) * ((N : ℚ) + 7) ^ 2) * coeff (N + 0) G = 0 := by
  have h := congrArg (coeff (N + 7)) (hTC T G hT hG)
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
  have e5_0 : coeff (N + 7) (X ^ 5 * (G)) = ((N : ℚ) + 2) ^ 0 * coeff (N + 2) G := by
    rw [show N + 7 = N + 2 + 5 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e6_0 : coeff (N + 7) (X ^ 6 * (G)) = ((N : ℚ) + 1) ^ 0 * coeff (N + 1) G := by
    rw [show N + 7 = N + 1 + 6 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e7_0 : coeff (N + 7) (X ^ 7 * (G)) = ((N : ℚ) + 0) ^ 0 * coeff (N + 0) G := by
    rw [show N + 7 = N + 0 + 7 from rfl, coeff_X_pow_mul]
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
  have e6_1 : coeff (N + 7) (X ^ 6 * (X * derivative ℚ G)) = ((N : ℚ) + 1) ^ 1 * coeff (N + 1) G := by
    rw [show N + 7 = N + 1 + 6 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e7_1 : coeff (N + 7) (X ^ 7 * (X * derivative ℚ G)) = ((N : ℚ) + 0) ^ 1 * coeff (N + 0) G := by
    rw [show N + 7 = N + 0 + 7 from rfl, coeff_X_pow_mul, coeff_theta]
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
  have e6_2 : coeff (N + 7) (X ^ 6 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 1) ^ 2 * coeff (N + 1) G := by
    rw [show N + 7 = N + 1 + 6 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e7_2 : coeff (N + 7) (X ^ 7 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 0) ^ 2 * coeff (N + 0) G := by
    rw [show N + 7 = N + 0 + 7 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have s2 : coeff (N + 7) (X ^ 2 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s3 : coeff (N + 7) (X ^ 3 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s4 : coeff (N + 7) (X ^ 4 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [map_add, map_sub, coeff_C_mul, e2_0, e3_0, e4_0, e5_0, e6_0, e7_0, e0_1, e1_1, e2_1, e3_1, e4_1, e5_1, e6_1, e7_1, e0_2, e1_2, e2_2, e3_2, e4_2, e5_2, e6_2, e7_2, s2, s3, s4, map_zero, mul_zero, sub_zero, add_zero] at h
  linear_combination h

end OMA.P359984

theorem OMA.solution : type_of% @OMA.S_oeis_a359984.main := by
  intro T G hT _ hG n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 7 := ⟨n - 7, by omega⟩
  have h := OMA.P359984.hrec T G hT hG N
  have t1 : N + 7 - 1 = N + 6 := by omega
  have t2 : N + 7 - 2 = N + 5 := by omega
  have t3 : N + 7 - 3 = N + 4 := by omega
  have t4 : N + 7 - 4 = N + 3 := by omega
  have t5 : N + 7 - 5 = N + 2 := by omega
  have t6 : N + 7 - 6 = N + 1 := by omega
  have t7 : N + 7 - 7 = N + 0 := by omega
  simp only [t1, t2, t3, t4, t5, t6, t7]
  push_cast
  linear_combination h
