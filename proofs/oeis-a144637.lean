import OMAStatements.S_oeis_a144637
import Mathlib

namespace OMA.P144637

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
lemma dl0 : derivative ℚ (5 + 12 * X + 9 * X ^ 2 : PowerSeries ℚ) = 12 + 18 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl1 : derivative ℚ (10 + 6 * X : PowerSeries ℚ) = 6 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl2 : derivative ℚ (-21 - 27 * X : PowerSeries ℚ) = -27 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl3 : derivative ℚ (-5 + 3 * X + 27 * X ^ 2 + 27 * X ^ 3 : PowerSeries ℚ) = 3 + 54 * X + 81 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl4 : derivative ℚ (0 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl5 : derivative ℚ (-5 - 3 * X : PowerSeries ℚ) = -3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl6 : derivative ℚ (1 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl7 : derivative ℚ (12 * X : PowerSeries ℚ) = 12 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl8 : derivative ℚ (-2 + 6 * X : PowerSeries ℚ) = 6 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl9 : derivative ℚ (2 + 6 * X : PowerSeries ℚ) = 6 := by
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
lemma nz_wu : (6 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

set_option maxHeartbeats 1600000 in
lemma nz_w : (X ^ 0 * (6) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_wu

set_option maxHeartbeats 1600000 in
lemma nz_cu : (10 + 24 * X + 18 * X ^ 2 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

set_option maxHeartbeats 1600000 in
lemma nz_c : (X ^ 0 * (10 + 24 * X + 18 * X ^ 2) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_cu

set_option maxHeartbeats 1600000 in
lemma nz_gu : (-1 + 3 * X : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

set_option maxHeartbeats 1600000 in
lemma nz_g : (X ^ 0 * (-1 + 3 * X) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_gu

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
lemma hB1 (T G : PowerSeries ℚ) (hT : T ^ 3 + 3 * T ^ 2 + 6 * T = 6 * X) (hG : 2 * G = T ^ 2) : (5 + 12 * X + 9 * X ^ 2) * derivative ℚ T = (5 + 3 * X) + (4 + 3 * X) * T + (1) * T ^ 2 := by
  have h := congrArg (derivative ℚ) hT
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, dOfNat, Derivation.map_natCast, Derivation.map_one_eq_zero,
    Nat.reduceSub, pow_one] at h
  have hm : (X ^ 0 * (6)) * ((5 + 12 * X + 9 * X ^ 2) * derivative ℚ T - ((5 + 3 * X) + (4 + 3 * X) * T + (1) * T ^ 2)) = 0 := by
    linear_combination (5 + 4 * T + T ^ 2 + 3 * X + 3 * X * T) * h + (-9 * derivative ℚ T - 3 * T * derivative ℚ T - 9 * X * derivative ℚ T) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_w
  linear_combination this

set_option maxHeartbeats 1600000 in
lemma hB2 (T G : PowerSeries ℚ) (hT : T ^ 3 + 3 * T ^ 2 + 6 * T = 6 * X) (hG : 2 * G = T ^ 2) : (5 + 12 * X + 9 * X ^ 2) * derivative ℚ (T ^ 2) = (12 * X) + (-2 + 6 * X) * T + (2 + 6 * X) * T ^ 2 := by
  have hd : derivative ℚ (T ^ 2) = 2 * T ^ 1 * derivative ℚ T := by
    rw [Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.reduceSub, pow_one]
    try push_cast
    try ring
  rw [hd]
  have hm : (X ^ 0 * (1)) * ((5 + 12 * X + 9 * X ^ 2) * (2 * T ^ 1 * derivative ℚ T) - ((12 * X) + (-2 + 6 * X) * T + (2 + 6 * X) * T ^ 2)) = 0 := by
    linear_combination (2 * T) * hB1 T G hT hG + (2) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_2
  linear_combination this

set_option maxHeartbeats 1600000 in
lemma e0 (T G : PowerSeries ℚ) (hT : T ^ 3 + 3 * T ^ 2 + 6 * T = 6 * X) (hG : 2 * G = T ^ 2) : ((2) * G) = (0) + (0) * T + (1) * T ^ 2 := by
  have hm : (X ^ 0 * (1)) * (((2) * G) - ((0) + (0) * T + (1) * T ^ 2)) = 0 := by
    linear_combination (1) * hG + (0) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_f
  linear_combination this

set_option maxHeartbeats 1600000 in
lemma e1 (T G : PowerSeries ℚ) (hT : T ^ 3 + 3 * T ^ 2 + 6 * T = 6 * X) (hG : 2 * G = T ^ 2) : ((5 + 12 * X + 9 * X ^ 2) * derivative ℚ ((2) * G)) = (12 * X) + (-2 + 6 * X) * T + (2 + 6 * X) * T ^ 2 := by
  have h := modk_d T (T ^ 2) ((2) * G) (5 + 12 * X + 9 * X ^ 2) (0) (0) (1) (0) (0) (0) (5 + 3 * X) (4 + 3 * X) (1) (12 * X) (-2 + 6 * X) (2 + 6 * X)
    dl4 dl4 dl6 (hB1 T G hT hG) (hB2 T G hT hG) (e0 T G hT hG)
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma e2 (T G : PowerSeries ℚ) (hT : T ^ 3 + 3 * T ^ 2 + 6 * T = 6 * X) (hG : 2 * G = T ^ 2) : ((5 + 12 * X + 9 * X ^ 2) * derivative ℚ ((5 + 12 * X + 9 * X ^ 2) * derivative ℚ ((2) * G))) = (50 + 192 * X + 198 * X ^ 2) + (18 + 90 * X + 108 * X ^ 2) * T + (32 + 102 * X + 90 * X ^ 2) * T ^ 2 := by
  have h := modk_d T (T ^ 2) ((5 + 12 * X + 9 * X ^ 2) * derivative ℚ ((2) * G)) (5 + 12 * X + 9 * X ^ 2) (12 * X) (-2 + 6 * X) (2 + 6 * X) (12) (6) (6) (5 + 3 * X) (4 + 3 * X) (1) (12 * X) (-2 + 6 * X) (2 + 6 * X)
    dl7 dl8 dl9 (hB1 T G hT hG) (hB2 T G hT hG) (e1 T G hT hG)
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma hZ (T G : PowerSeries ℚ) (hT : T ^ 3 + 3 * T ^ 2 + 6 * T = 6 * X) (hG : 2 * G = T ^ 2) : (10 + 6 * X) * G + (-21 - 27 * X) * derivative ℚ G + (-5 + 3 * X + 27 * X ^ 2 + 27 * X ^ 3) * derivative ℚ (derivative ℚ G) = -5 - 3 * X := by
  have h : (50 + 150 * X + 162 * X ^ 2 + 54 * X ^ 3) * ((2) * G) + (-9 - 45 * X - 54 * X ^ 2) * ((5 + 12 * X + 9 * X ^ 2) * derivative ℚ ((2) * G)) + (-1 + 3 * X) * ((5 + 12 * X + 9 * X ^ 2) * derivative ℚ ((5 + 12 * X + 9 * X ^ 2) * derivative ℚ ((2) * G))) = -50 - 150 * X - 162 * X ^ 2 - 54 * X ^ 3 := by
    linear_combination (50 + 150 * X + 162 * X ^ 2 + 54 * X ^ 3) * e0 T G hT hG + (-9 - 45 * X - 54 * X ^ 2) * e1 T G hT hG + (-1 + 3 * X) * e2 T G hT hG
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, dOfNat, Derivation.map_natCast, Derivation.map_one_eq_zero,
    Nat.reduceSub, pow_one] at h
  have hm : (X ^ 0 * (10 + 24 * X + 18 * X ^ 2)) * ((10 + 6 * X) * G + (-21 - 27 * X) * derivative ℚ G + (-5 + 3 * X + 27 * X ^ 2 + 27 * X ^ 3) * derivative ℚ (derivative ℚ G) - (-5 - 3 * X)) = 0 := by
    linear_combination h
  have := (mul_eq_zero.mp hm).resolve_left nz_c
  linear_combination this

set_option maxHeartbeats 1600000 in
lemma hT3 (T G : PowerSeries ℚ) (hT : T ^ 3 + 3 * T ^ 2 + 6 * T = 6 * X) (hG : 2 * G = T ^ 2) : (10 * X ^ 2) * G + (-21 * X ^ 2 + 12 * X ^ 3) * derivative ℚ G + (-5 * X ^ 2 + 96 * X ^ 3 + 153 * X ^ 4) * derivative ℚ (derivative ℚ G) + (30 * X ^ 3 + 72 * X ^ 4 + 54 * X ^ 5) * derivative ℚ (derivative ℚ (derivative ℚ G)) - (-5 * X ^ 2) = 0 := by
  have h0 := hZ T G hT hG
  have hp1 : (10 + 6 * X) * G + (-21 - 27 * X) * derivative ℚ G + (-5 + 3 * X + 27 * X ^ 2 + 27 * X ^ 3) * derivative ℚ (derivative ℚ G) + (0) * derivative ℚ (derivative ℚ (derivative ℚ G)) = -5 - 3 * X := by linear_combination h0
  have h1 := ord3_d G (10 + 6 * X) (6) (-21 - 27 * X) (-27) (-5 + 3 * X + 27 * X ^ 2 + 27 * X ^ 3) (3 + 54 * X + 81 * X ^ 2) (0) (0) (-5 - 3 * X) (-3) dl1 dl2 dl3 dl4 dl5 hp1
  have hm : (X ^ 0 * (-1 + 3 * X)) * ((10 * X ^ 2) * G + (-21 * X ^ 2 + 12 * X ^ 3) * derivative ℚ G + (-5 * X ^ 2 + 96 * X ^ 3 + 153 * X ^ 4) * derivative ℚ (derivative ℚ G) + (30 * X ^ 3 + 72 * X ^ 4 + 54 * X ^ 5) * derivative ℚ (derivative ℚ (derivative ℚ G)) - (-5 * X ^ 2)) = 0 := by
    linear_combination (-X ^ 2) * h0 + (6 * X ^ 3) * h1
  exact (mul_eq_zero.mp hm).resolve_left nz_g

set_option maxHeartbeats 1600000 in
lemma hTC (T G : PowerSeries ℚ) (hT : T ^ 3 + 3 * T ^ 2 + 6 * T = 6 * X) (hG : 2 * G = T ^ 2) : C (10 : ℚ) * (X ^ 2 * (G)) + C (65 : ℚ) * (X ^ 0 * (X * derivative ℚ G)) + C (27 : ℚ) * (X ^ 1 * (X * derivative ℚ G)) + C (-33 : ℚ) * (X ^ 2 * (X * derivative ℚ G)) + C (-95 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) + C (-120 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) + C (-9 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) + C (30 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (72 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (54 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) - (C (-5 : ℚ) * X ^ 2) = 0 := by
  have h := hT3 T G hT hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h + (-95 - 120 * X - 9 * X ^ 2) * theta2 G + (30 + 72 * X + 54 * X ^ 2) * theta3 G

set_option maxHeartbeats 1600000 in
lemma hrec (T G : PowerSeries ℚ) (hT : T ^ 3 + 3 * T ^ 2 + 6 * T = 6 * X) (hG : 2 * G = T ^ 2) (N : ℕ) : ((65) * ((N : ℚ) + 3) ^ 1 + (-95) * ((N : ℚ) + 3) ^ 2 + (30) * ((N : ℚ) + 3) ^ 3) * coeff (N + 3) G + ((-219) * ((N : ℚ) + 3) ^ 0 + (483) * ((N : ℚ) + 3) ^ 1 + (-336) * ((N : ℚ) + 3) ^ 2 + (72) * ((N : ℚ) + 3) ^ 3) * coeff (N + 2) G + ((-392) * ((N : ℚ) + 3) ^ 0 + (651) * ((N : ℚ) + 3) ^ 1 + (-333) * ((N : ℚ) + 3) ^ 2 + (54) * ((N : ℚ) + 3) ^ 3) * coeff (N + 1) G = 0 := by
  have h := congrArg (coeff (N + 3)) (hTC T G hT hG)
  have e2_0 : coeff (N + 3) (X ^ 2 * (G)) = ((N : ℚ) + 1) ^ 0 * coeff (N + 1) G := by
    rw [show N + 3 = N + 1 + 2 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e0_1 : coeff (N + 3) (X ^ 0 * (X * derivative ℚ G)) = ((N : ℚ) + 3) ^ 1 * coeff (N + 3) G := by
    rw [show N + 3 = N + 3 + 0 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e1_1 : coeff (N + 3) (X ^ 1 * (X * derivative ℚ G)) = ((N : ℚ) + 2) ^ 1 * coeff (N + 2) G := by
    rw [show N + 3 = N + 2 + 1 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e2_1 : coeff (N + 3) (X ^ 2 * (X * derivative ℚ G)) = ((N : ℚ) + 1) ^ 1 * coeff (N + 1) G := by
    rw [show N + 3 = N + 1 + 2 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e0_2 : coeff (N + 3) (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 3) ^ 2 * coeff (N + 3) G := by
    rw [show N + 3 = N + 3 + 0 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e1_2 : coeff (N + 3) (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 2) ^ 2 * coeff (N + 2) G := by
    rw [show N + 3 = N + 2 + 1 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e2_2 : coeff (N + 3) (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 1) ^ 2 * coeff (N + 1) G := by
    rw [show N + 3 = N + 1 + 2 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e0_3 : coeff (N + 3) (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 3) ^ 3 * coeff (N + 3) G := by
    rw [show N + 3 = N + 3 + 0 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e1_3 : coeff (N + 3) (X ^ 1 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 2) ^ 3 * coeff (N + 2) G := by
    rw [show N + 3 = N + 2 + 1 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e2_3 : coeff (N + 3) (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 1) ^ 3 * coeff (N + 1) G := by
    rw [show N + 3 = N + 1 + 2 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have s2 : coeff (N + 3) (X ^ 2 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [map_add, map_sub, coeff_C_mul, e2_0, e0_1, e1_1, e2_1, e0_2, e1_2, e2_2, e0_3, e1_3, e2_3, s2, map_zero, mul_zero, sub_zero, add_zero] at h
  linear_combination h

set_option maxHeartbeats 3200000 in
lemma aux : ∀ B G : ℚ⟦X⟧, B ^ 3 + 3 * B ^ 2 + 6 * B = 6 * X →
    2 * G = B ^ 2 →
    ∀ n : ℕ, 3 ≤ n →
      5 * (6 * (n : ℚ) - 13) * (n : ℚ) * ((n : ℚ) - 1) * coeff n G +
        3 * (24 * (n : ℚ) ^ 2 - 88 * (n : ℚ) + 73) * ((n : ℚ) - 1) * coeff (n - 1) G +
        (3 * (n : ℚ) - 7) * (3 * (n : ℚ) - 8) * (6 * (n : ℚ) - 7) * coeff (n - 2) G = 0 := by
  intro T G hT hG n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 3 := ⟨n - 3, by omega⟩
  have h := hrec T G hT hG N
  have t1 : N + 3 - 1 = N + 2 := by omega
  have t2 : N + 3 - 2 = N + 1 := by omega
  simp only [t1, t2]
  push_cast
  linear_combination h

end OMA.P144637

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a144637.main := by
  intro B A _ hB hA n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 3 := ⟨n - 3, by omega⟩
  have h := OMA.P144637.aux B A hB hA (N + 3) (by omega)
  have t1 : N + 3 - 1 = N + 2 := by omega
  have t2 : N + 3 - 2 = N + 1 := by omega
  simp only [t1, t2] at h ⊢
  have f2 : ((N + 2).factorial : ℚ) = ((N : ℚ) + 2) * (N + 1).factorial := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have f3 : ((N + 3).factorial : ℚ) = ((N : ℚ) + 3) * (((N : ℚ) + 2) * (N + 1).factorial) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  rw [f3, f2]
  push_cast at h ⊢
  linear_combination ((N + 1).factorial : ℚ) * h
