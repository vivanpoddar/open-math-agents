import OMAStatements.S_oeis_a078532
import Mathlib

namespace OMA.P078532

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
lemma dl0 : derivative ℚ (-X + 6912 * X ^ 4 : PowerSeries ℚ) = -1 + 27648 * X ^ 3 := by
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
lemma dl3 : derivative ℚ (-144 * X ^ 2 : PowerSeries ℚ) = -288 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl4 : derivative ℚ (-1728 * X ^ 3 : PowerSeries ℚ) = -5184 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl5 : derivative ℚ (-3 * X : PowerSeries ℚ) = -3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl6 : derivative ℚ (108 * X ^ 2 : PowerSeries ℚ) = 216 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl7 : derivative ℚ (36 * X ^ 2 - 1741824 * X ^ 5 : PowerSeries ℚ) = 72 * X - 8709120 * X ^ 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl8 : derivative ℚ (2160 * X ^ 3 - 32845824 * X ^ 6 : PowerSeries ℚ) = 6480 * X ^ 2 - 197074944 * X ^ 5 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl9 : derivative ℚ (3 * X - 51840 * X ^ 4 : PowerSeries ℚ) = 3 - 207360 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl10 : derivative ℚ (54 * X ^ 2 + 746496 * X ^ 5 : PowerSeries ℚ) = 108 * X + 3732480 * X ^ 4 := by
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
lemma nz_wu : (3 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

set_option maxHeartbeats 1600000 in
lemma nz_w : (X ^ 0 * (3) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_wu

set_option maxHeartbeats 1600000 in
lemma nz_cu : (1 - 13824 * X ^ 3 + 47775744 * X ^ 6 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

set_option maxHeartbeats 1600000 in
lemma nz_c : (X ^ 2 * (1 - 13824 * X ^ 3 + 47775744 * X ^ 6) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_cu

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
lemma hB1 (T G : PowerSeries ℚ) (hT : T ^ 3 - 9 * X * T ^ 4 = 1) (hG : G = T) : (-X + 6912 * X ^ 4) * derivative ℚ T = (-144 * X ^ 2) + (-1728 * X ^ 3) * T + (-3 * X) * T ^ 2 + (108 * X ^ 2) * T ^ 3 := by
  have h := congrArg (derivative ℚ) hT
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, dOfNat, Derivation.map_natCast, Derivation.map_one_eq_zero,
    Nat.reduceSub, pow_one] at h
  have hm : (X ^ 0 * (3)) * ((-X + 6912 * X ^ 4) * derivative ℚ T - ((-144 * X ^ 2) + (-1728 * X ^ 3) * T + (-3 * X) * T ^ 2 + (108 * X ^ 2) * T ^ 3)) = 0 := by
    linear_combination (-X * T - 3 * X ^ 2 * T ^ 2 - 144 * X ^ 3 + 108 * X ^ 3 * T ^ 3 + 5184 * X ^ 4 * T) * h + (3 * X * derivative ℚ T - 9 * X * T ^ 2 - 432 * X ^ 2 - 108 * X ^ 2 * T ^ 3 - 5184 * X ^ 3 * T - 432 * X ^ 3 * T ^ 2 * derivative ℚ T - 20736 * X ^ 4 * derivative ℚ T) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_w
  linear_combination this

set_option maxHeartbeats 1600000 in
lemma hB2 (T G : PowerSeries ℚ) (hT : T ^ 3 - 9 * X * T ^ 4 = 1) (hG : G = T) : (-X + 6912 * X ^ 4) * derivative ℚ (T ^ 2) = (-24 * X) + (-288 * X ^ 2) * T + (-3456 * X ^ 3) * T ^ 2 + (18 * X) * T ^ 3 := by
  have hd : derivative ℚ (T ^ 2) = 2 * T ^ 1 * derivative ℚ T := by
    rw [Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.reduceSub, pow_one]
    try push_cast
    try ring
  rw [hd]
  have hm : (X ^ 0 * (1)) * ((-X + 6912 * X ^ 4) * (2 * T ^ 1 * derivative ℚ T) - ((-24 * X) + (-288 * X ^ 2) * T + (-3456 * X ^ 3) * T ^ 2 + (18 * X) * T ^ 3)) = 0 := by
    linear_combination (2 * T) * hB1 T G hT hG + (-24 * X) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_2
  linear_combination this

set_option maxHeartbeats 1600000 in
lemma hB3 (T G : PowerSeries ℚ) (hT : T ^ 3 - 9 * X * T ^ 4 = 1) (hG : G = T) : (-X + 6912 * X ^ 4) * derivative ℚ (T ^ 3) = (-3) + (-36 * X) * T + (-432 * X ^ 2) * T ^ 2 + (3 - 5184 * X ^ 3) * T ^ 3 := by
  have hd : derivative ℚ (T ^ 3) = 3 * T ^ 2 * derivative ℚ T := by
    rw [Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.reduceSub, pow_one]
    try push_cast
    try ring
  rw [hd]
  have hm : (X ^ 0 * (1)) * ((-X + 6912 * X ^ 4) * (3 * T ^ 2 * derivative ℚ T) - ((-3) + (-36 * X) * T + (-432 * X ^ 2) * T ^ 2 + (3 - 5184 * X ^ 3) * T ^ 3)) = 0 := by
    linear_combination (3 * T ^ 2) * hB1 T G hT hG + (-3 - 36 * X * T) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_3
  linear_combination this

set_option maxHeartbeats 1600000 in
lemma e0 (T G : PowerSeries ℚ) (hT : T ^ 3 - 9 * X * T ^ 4 = 1) (hG : G = T) : ((1) * G) = (0) + (1) * T + (0) * T ^ 2 + (0) * T ^ 3 := by
  have hm : (X ^ 0 * (1)) * (((1) * G) - ((0) + (1) * T + (0) * T ^ 2 + (0) * T ^ 3)) = 0 := by
    linear_combination (1) * hG + (0) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_f
  linear_combination this

set_option maxHeartbeats 1600000 in
lemma e1 (T G : PowerSeries ℚ) (hT : T ^ 3 - 9 * X * T ^ 4 = 1) (hG : G = T) : ((-X + 6912 * X ^ 4) * derivative ℚ ((1) * G)) = (-144 * X ^ 2) + (-1728 * X ^ 3) * T + (-3 * X) * T ^ 2 + (108 * X ^ 2) * T ^ 3 := by
  have h := modk_d T (T ^ 2) (T ^ 3) ((1) * G) (-X + 6912 * X ^ 4) (0) (1) (0) (0) (0) (0) (0) (0) (-144 * X ^ 2) (-1728 * X ^ 3) (-3 * X) (108 * X ^ 2) (-24 * X) (-288 * X ^ 2) (-3456 * X ^ 3) (18 * X) (-3) (-36 * X) (-432 * X ^ 2) (3 - 5184 * X ^ 3)
    dl1 dl2 dl1 dl1 (hB1 T G hT hG) (hB2 T G hT hG) (hB3 T G hT hG) (e0 T G hT hG)
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma e2 (T G : PowerSeries ℚ) (hT : T ^ 3 - 9 * X * T ^ 4 = 1) (hG : G = T) : ((-X + 6912 * X ^ 4) * derivative ℚ ((-X + 6912 * X ^ 4) * derivative ℚ ((1) * G))) = (36 * X ^ 2 - 1741824 * X ^ 5) + (2160 * X ^ 3 - 32845824 * X ^ 6) * T + (3 * X - 51840 * X ^ 4) * T ^ 2 + (54 * X ^ 2 + 746496 * X ^ 5) * T ^ 3 := by
  have h := modk_d T (T ^ 2) (T ^ 3) ((-X + 6912 * X ^ 4) * derivative ℚ ((1) * G)) (-X + 6912 * X ^ 4) (-144 * X ^ 2) (-1728 * X ^ 3) (-3 * X) (108 * X ^ 2) (-288 * X) (-5184 * X ^ 2) (-3) (216 * X) (-144 * X ^ 2) (-1728 * X ^ 3) (-3 * X) (108 * X ^ 2) (-24 * X) (-288 * X ^ 2) (-3456 * X ^ 3) (18 * X) (-3) (-36 * X) (-432 * X ^ 2) (3 - 5184 * X ^ 3)
    dl3 dl4 dl5 dl6 (hB1 T G hT hG) (hB2 T G hT hG) (hB3 T G hT hG) (e1 T G hT hG)
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma e3 (T G : PowerSeries ℚ) (hT : T ^ 3 - 9 * X * T ^ 4 = 1) (hG : G = T) : ((-X + 6912 * X ^ 4) * derivative ℚ ((-X + 6912 * X ^ 4) * derivative ℚ ((-X + 6912 * X ^ 4) * derivative ℚ ((1) * G)))) = (-306 * X ^ 2 + 7900416 * X ^ 5 - 55467638784 * X ^ 8) + (-9288 * X ^ 3 + 226188288 * X ^ 6 - 1305424429056 * X ^ 9) * T + (-3 * X + 187920 * X ^ 4 - 1478062080 * X ^ 7) * T ^ 2 + (108 * X ^ 2 - 1726272 * X ^ 5 + 18381717504 * X ^ 8) * T ^ 3 := by
  have h := modk_d T (T ^ 2) (T ^ 3) ((-X + 6912 * X ^ 4) * derivative ℚ ((-X + 6912 * X ^ 4) * derivative ℚ ((1) * G))) (-X + 6912 * X ^ 4) (36 * X ^ 2 - 1741824 * X ^ 5) (2160 * X ^ 3 - 32845824 * X ^ 6) (3 * X - 51840 * X ^ 4) (54 * X ^ 2 + 746496 * X ^ 5) (72 * X - 8709120 * X ^ 4) (6480 * X ^ 2 - 197074944 * X ^ 5) (3 - 207360 * X ^ 3) (108 * X + 3732480 * X ^ 4) (-144 * X ^ 2) (-1728 * X ^ 3) (-3 * X) (108 * X ^ 2) (-24 * X) (-288 * X ^ 2) (-3456 * X ^ 3) (18 * X) (-3) (-36 * X) (-432 * X ^ 2) (3 - 5184 * X ^ 3)
    dl7 dl8 dl9 dl10 (hB1 T G hT hG) (hB2 T G hT hG) (hB3 T G hT hG) (e2 T G hT hG)
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma hZ (T G : PowerSeries ℚ) (hT : T ^ 3 - 9 * X * T ^ 4 = 1) (hG : G = T) : (7560 * X) * G + (75600 * X ^ 2) * derivative ℚ G + (-3 + 51840 * X ^ 3) * derivative ℚ (derivative ℚ G) + (-X + 6912 * X ^ 4) * derivative ℚ (derivative ℚ (derivative ℚ G)) = -162 := by
  have h : (7560 * X ^ 3 - 104509440 * X ^ 6 + 361184624640 * X ^ 9) * ((1) * G) + (-1 + 31536 * X ^ 3 + 44789760 * X ^ 6) * ((-X + 6912 * X ^ 4) * derivative ℚ ((1) * G)) + (-31104 * X ^ 3) * ((-X + 6912 * X ^ 4) * derivative ℚ ((-X + 6912 * X ^ 4) * derivative ℚ ((1) * G))) + (1) * ((-X + 6912 * X ^ 4) * derivative ℚ ((-X + 6912 * X ^ 4) * derivative ℚ ((-X + 6912 * X ^ 4) * derivative ℚ ((1) * G)))) = -162 * X ^ 2 + 2239488 * X ^ 5 - 7739670528 * X ^ 8 := by
    linear_combination (7560 * X ^ 3 - 104509440 * X ^ 6 + 361184624640 * X ^ 9) * e0 T G hT hG + (-1 + 31536 * X ^ 3 + 44789760 * X ^ 6) * e1 T G hT hG + (-31104 * X ^ 3) * e2 T G hT hG + (1) * e3 T G hT hG
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, dOfNat, Derivation.map_natCast, Derivation.map_one_eq_zero,
    Nat.reduceSub, pow_one] at h
  have hm : (X ^ 2 * (1 - 13824 * X ^ 3 + 47775744 * X ^ 6)) * ((7560 * X) * G + (75600 * X ^ 2) * derivative ℚ G + (-3 + 51840 * X ^ 3) * derivative ℚ (derivative ℚ G) + (-X + 6912 * X ^ 4) * derivative ℚ (derivative ℚ (derivative ℚ G)) - (-162)) = 0 := by
    linear_combination h
  have := (mul_eq_zero.mp hm).resolve_left nz_c
  linear_combination this

set_option maxHeartbeats 1600000 in
lemma hT3 (T G : PowerSeries ℚ) (hT : T ^ 3 - 9 * X * T ^ 4 = 1) (hG : G = T) : (-7560 * X ^ 3) * G + (-75600 * X ^ 4) * derivative ℚ G + (3 * X ^ 2 - 51840 * X ^ 5) * derivative ℚ (derivative ℚ G) + (X ^ 3 - 6912 * X ^ 6) * derivative ℚ (derivative ℚ (derivative ℚ G)) - (162 * X ^ 2) = 0 := by
  have h0 := hZ T G hT hG
  have hm : (X ^ 0 * (1)) * ((-7560 * X ^ 3) * G + (-75600 * X ^ 4) * derivative ℚ G + (3 * X ^ 2 - 51840 * X ^ 5) * derivative ℚ (derivative ℚ G) + (X ^ 3 - 6912 * X ^ 6) * derivative ℚ (derivative ℚ (derivative ℚ G)) - (162 * X ^ 2)) = 0 := by
    linear_combination (-X ^ 2) * h0
  exact (mul_eq_zero.mp hm).resolve_left nz_g

set_option maxHeartbeats 1600000 in
lemma hTC (T G : PowerSeries ℚ) (hT : T ^ 3 - 9 * X * T ^ 4 = 1) (hG : G = T) : C (-7560 : ℚ) * (X ^ 3 * (G)) + C (-1 : ℚ) * (X ^ 0 * (X * derivative ℚ G)) + C (-37584 : ℚ) * (X ^ 3 * (X * derivative ℚ G)) + C (-31104 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ G))) + C (1 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (-6912 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) - (C (162 : ℚ) * X ^ 2) = 0 := by
  have h := hT3 T G hT hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h + (-31104 * X ^ 3) * theta2 G + (1 - 6912 * X ^ 3) * theta3 G

set_option maxHeartbeats 1600000 in
lemma hrec (T G : PowerSeries ℚ) (hT : T ^ 3 - 9 * X * T ^ 4 = 1) (hG : G = T) (N : ℕ) : ((-1) * ((N : ℚ) + 3) ^ 1 + (1) * ((N : ℚ) + 3) ^ 3) * coeff (N + 3) G + ((11880) * ((N : ℚ) + 3) ^ 0 + (-37584) * ((N : ℚ) + 3) ^ 1 + (31104) * ((N : ℚ) + 3) ^ 2 + (-6912) * ((N : ℚ) + 3) ^ 3) * coeff (N + 0) G = 0 := by
  have h := congrArg (coeff (N + 3)) (hTC T G hT hG)
  have e3_0 : coeff (N + 3) (X ^ 3 * (G)) = ((N : ℚ) + 0) ^ 0 * coeff (N + 0) G := by
    rw [show N + 3 = N + 0 + 3 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e0_1 : coeff (N + 3) (X ^ 0 * (X * derivative ℚ G)) = ((N : ℚ) + 3) ^ 1 * coeff (N + 3) G := by
    rw [show N + 3 = N + 3 + 0 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e3_1 : coeff (N + 3) (X ^ 3 * (X * derivative ℚ G)) = ((N : ℚ) + 0) ^ 1 * coeff (N + 0) G := by
    rw [show N + 3 = N + 0 + 3 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e3_2 : coeff (N + 3) (X ^ 3 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 0) ^ 2 * coeff (N + 0) G := by
    rw [show N + 3 = N + 0 + 3 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e0_3 : coeff (N + 3) (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 3) ^ 3 * coeff (N + 3) G := by
    rw [show N + 3 = N + 3 + 0 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e3_3 : coeff (N + 3) (X ^ 3 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 0) ^ 3 * coeff (N + 0) G := by
    rw [show N + 3 = N + 0 + 3 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have s2 : coeff (N + 3) (X ^ 2 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [map_add, map_sub, coeff_C_mul, e3_0, e0_1, e3_1, e3_2, e0_3, e3_3, s2, map_zero, mul_zero, sub_zero, add_zero] at h
  linear_combination h

end OMA.P078532

theorem OMA.solution : type_of% @OMA.S_oeis_a078532.main := by
  intro G _ hT n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 3 := ⟨n - 3, by omega⟩
  have h := OMA.P078532.hrec G G hT rfl N
  have t3 : N + 3 - 3 = N + 0 := by omega
  simp only [t3]
  push_cast
  linear_combination h
