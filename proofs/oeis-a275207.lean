import OMAStatements.S_oeis_a275207
import Mathlib

namespace OMA.P275207

open PowerSeries

set_option maxHeartbeats 1600000 in
lemma dOfNat (m : ℕ) [m.AtLeastTwo] : derivative ℚ (ofNat(m) : PowerSeries ℚ) = 0 := by
  rw [← Nat.cast_ofNat (R := PowerSeries ℚ)]
  exact Derivation.map_natCast _ _

set_option maxHeartbeats 1600000 in
lemma half (a : PowerSeries ℚ) (h : 2 * a = 0) : a = 0 := by
  have h2 : (2 : PowerSeries ℚ) ≠ 0 := by
    intro h
    have h' := congrArg constantCoeff h
    simp only [map_ofNat, map_zero] at h'
    norm_num at h'
  exact (mul_eq_zero.mp h).resolve_left h2

set_option maxHeartbeats 1600000 in
lemma mod_d0 (W U H a b a' b' : PowerSeries ℚ) (ha : derivative ℚ a = a') (hb : derivative ℚ b = b')
    (e0 : H = a * W + b * U) :
    derivative ℚ H = a' * W + a * derivative ℚ W + b' * U + b * derivative ℚ U := by
  have h := congrArg (derivative ℚ) e0
  simp only [map_add, Derivation.leibniz, smul_eq_mul] at h
  rw [ha, hb] at h
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma mod_d (W U H K K' p q r s a b a' b' : PowerSeries ℚ) (hK : derivative ℚ K = K')
    (ha : derivative ℚ a = a') (hb : derivative ℚ b = b')
    (hW : K * derivative ℚ W = p * W + q * U) (hU : K * derivative ℚ U = r * W + s * U)
    (e1 : K * derivative ℚ H = a * W + b * U) :
    K * (K' * derivative ℚ H + K * derivative ℚ (derivative ℚ H))
      = (a' * K + a * p + b * r) * W + (b' * K + a * q + b * s) * U := by
  have h := congrArg (derivative ℚ) e1
  simp only [map_add, Derivation.leibniz, smul_eq_mul] at h
  rw [hK, ha, hb] at h
  linear_combination K * h + a * hW + b * hU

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
lemma dDF : derivative ℚ (1 - 2 * X - 3 * X ^ 2 : PowerSeries ℚ) = -2 - 6 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dDK : derivative ℚ (1 - 2 * X ^ 2 - 3 * X ^ 4 : PowerSeries ℚ) = -4 * X - 12 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dM : derivative ℚ (2 - 4 * X - 10 * X ^ 2 + 8 * X ^ 3 + 6 * X ^ 4 + 12 * X ^ 5 + 18 * X ^ 6 : PowerSeries ℚ) = -4 - 20 * X + 24 * X ^ 2 + 24 * X ^ 3 + 60 * X ^ 4 + 108 * X ^ 5 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dal0 : derivative ℚ (-1 + X : PowerSeries ℚ) = 1 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dbe0 : derivative ℚ (-1 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma da1 : derivative ℚ (4 - 20 * X ^ 2 + 12 * X ^ 4 + 36 * X ^ 6 : PowerSeries ℚ) = -40 * X + 48 * X ^ 3 + 216 * X ^ 5 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma db1 : derivative ℚ (4 * X - 8 * X ^ 2 - 24 * X ^ 4 - 36 * X ^ 5 : PowerSeries ℚ) = 4 - 16 * X - 96 * X ^ 3 - 180 * X ^ 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dD : derivative ℚ (4 * X ^ 4 : PowerSeries ℚ) = 16 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dDp : derivative ℚ (16 * X ^ 3 : PowerSeries ℚ) = 48 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dP1 : derivative ℚ (2 - 2 * X - 2 * X ^ 2 : PowerSeries ℚ) = -2 - 4 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dP1p : derivative ℚ (-2 - 4 * X : PowerSeries ℚ) = -4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dx0 : derivative ℚ (48 * X ^ 2 - 144 * X ^ 3 - 264 * X ^ 4 + 600 * X ^ 5 + 272 * X ^ 6 + 48 * X ^ 7 - 384 * X ^ 8 - 480 * X ^ 9 - 576 * X ^ 10 + 864 * X ^ 11 + 2952 * X ^ 12 + 648 * X ^ 13 : PowerSeries ℚ) = 96 * X - 432 * X ^ 2 - 1056 * X ^ 3 + 3000 * X ^ 4 + 1632 * X ^ 5 + 336 * X ^ 6 - 3072 * X ^ 7 - 4320 * X ^ 8 - 5760 * X ^ 9 + 9504 * X ^ 10 + 35424 * X ^ 11 + 8424 * X ^ 12 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dx1 : derivative ℚ (32 * X ^ 3 - 96 * X ^ 4 - 168 * X ^ 5 + 376 * X ^ 6 + 496 * X ^ 7 - 144 * X ^ 8 - 1216 * X ^ 9 - 384 * X ^ 10 - 144 * X ^ 11 + 1008 * X ^ 12 + 2664 * X ^ 13 + 648 * X ^ 14 : PowerSeries ℚ) = 96 * X ^ 2 - 384 * X ^ 3 - 840 * X ^ 4 + 2256 * X ^ 5 + 3472 * X ^ 6 - 1152 * X ^ 7 - 10944 * X ^ 8 - 3840 * X ^ 9 - 1584 * X ^ 10 + 12096 * X ^ 11 + 34632 * X ^ 12 + 9072 * X ^ 13 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dx2 : derivative ℚ (4 * X ^ 4 - 12 * X ^ 5 - 20 * X ^ 6 + 44 * X ^ 7 + 88 * X ^ 8 - 40 * X ^ 9 - 248 * X ^ 10 - 24 * X ^ 11 + 36 * X ^ 12 + 180 * X ^ 13 + 396 * X ^ 14 + 108 * X ^ 15 : PowerSeries ℚ) = 16 * X ^ 3 - 60 * X ^ 4 - 120 * X ^ 5 + 308 * X ^ 6 + 704 * X ^ 7 - 360 * X ^ 8 - 2480 * X ^ 9 - 264 * X ^ 10 + 432 * X ^ 11 + 2340 * X ^ 12 + 5544 * X ^ 13 + 1620 * X ^ 14 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dx3 : derivative ℚ (0 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dx4 : derivative ℚ (48 * X ^ 2 - 64 * X ^ 3 - 144 * X ^ 4 + 96 * X ^ 5 - 112 * X ^ 6 + 144 * X ^ 8 + 288 * X ^ 9 : PowerSeries ℚ) = 96 * X - 192 * X ^ 2 - 576 * X ^ 3 + 480 * X ^ 4 - 672 * X ^ 5 + 1152 * X ^ 7 + 2592 * X ^ 8 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma nz_cu : (16 - 32 * X - 80 * X ^ 2 + 64 * X ^ 3 + 48 * X ^ 4 + 96 * X ^ 5 + 144 * X ^ 6 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

set_option maxHeartbeats 1600000 in
lemma nz_c : (X ^ 0 * (16 - 32 * X - 80 * X ^ 2 + 64 * X ^ 3 + 48 * X ^ 4 + 96 * X ^ 5 + 144 * X ^ 6) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_cu

set_option maxHeartbeats 1600000 in
lemma nz_gu : (4 - 4 * X - 8 * X ^ 2 - 8 * X ^ 3 + 36 * X ^ 4 + 12 * X ^ 5 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

set_option maxHeartbeats 1600000 in
lemma nz_g : (X ^ 2 * (4 - 4 * X - 8 * X ^ 2 - 8 * X ^ 3 + 36 * X ^ 4 + 12 * X ^ 5) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_gu

set_option maxHeartbeats 1600000 in
lemma nz_cgu : (1024 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

set_option maxHeartbeats 1600000 in
lemma nz_cg : (X ^ 12 * (1024) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_cgu

set_option maxHeartbeats 1600000 in
lemma hF1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hW : W ^ 2 = 1 - 2 * X ^ 2 - 3 * X ^ 4) (hG : 8 * X ^ 4 * G = (1 - X - T) ^ 2 + 2 * (1 - X ^ 2 - W)) : 2 * (1 - 2 * X - 3 * X ^ 2) * derivative ℚ T = (-2 - 6 * X) * T := by
  have hF' : T * T = 1 - 2 * X - 3 * X ^ 2 := by linear_combination hT
  have h := congrArg (derivative ℚ) hF'
  rw [Derivation.leibniz, dDF] at h
  simp only [smul_eq_mul] at h
  linear_combination T * h - 2 * derivative ℚ T * hT

set_option maxHeartbeats 1600000 in
lemma hK1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hW : W ^ 2 = 1 - 2 * X ^ 2 - 3 * X ^ 4) (hG : 8 * X ^ 4 * G = (1 - X - T) ^ 2 + 2 * (1 - X ^ 2 - W)) : 2 * (1 - 2 * X ^ 2 - 3 * X ^ 4) * derivative ℚ W = (-4 * X - 12 * X ^ 3) * W := by
  have hK' : W * W = 1 - 2 * X ^ 2 - 3 * X ^ 4 := by linear_combination hW
  have h := congrArg (derivative ℚ) hK'
  rw [Derivation.leibniz, dDK] at h
  simp only [smul_eq_mul] at h
  linear_combination W * h - 2 * derivative ℚ W * hW

set_option maxHeartbeats 1600000 in
lemma hW1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hW : W ^ 2 = 1 - 2 * X ^ 2 - 3 * X ^ 4) (hG : 8 * X ^ 4 * G = (1 - X - T) ^ 2 + 2 * (1 - X ^ 2 - W)) : (2 - 4 * X - 10 * X ^ 2 + 8 * X ^ 3 + 6 * X ^ 4 + 12 * X ^ 5 + 18 * X ^ 6) * derivative ℚ T = (-2 - 6 * X + 4 * X ^ 2 + 12 * X ^ 3 + 6 * X ^ 4 + 18 * X ^ 5) * T + (0) * W := by
  linear_combination (1 - 2 * X ^ 2 - 3 * X ^ 4) * hF1 T W G hT hW hG

set_option maxHeartbeats 1600000 in
lemma hU1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hW : W ^ 2 = 1 - 2 * X ^ 2 - 3 * X ^ 4) (hG : 8 * X ^ 4 * G = (1 - X - T) ^ 2 + 2 * (1 - X ^ 2 - W)) : (2 - 4 * X - 10 * X ^ 2 + 8 * X ^ 3 + 6 * X ^ 4 + 12 * X ^ 5 + 18 * X ^ 6) * derivative ℚ W = (0) * T + (-4 * X + 8 * X ^ 2 + 24 * X ^ 4 + 36 * X ^ 5) * W := by
  linear_combination (1 - 2 * X - 3 * X ^ 2) * hK1 T W G hT hW hG

set_option maxHeartbeats 1600000 in
lemma e0 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hW : W ^ 2 = 1 - 2 * X ^ 2 - 3 * X ^ 4) (hG : 8 * X ^ 4 * G = (1 - X - T) ^ 2 + 2 * (1 - X ^ 2 - W)) : ((4 * X ^ 4) * G - (2 - 2 * X - 2 * X ^ 2)) = (-1 + X) * T + (-1) * W := by
  have hm : (X ^ 12 * (1024)) * (((4 * X ^ 4) * G - (2 - 2 * X - 2 * X ^ 2)) - ((-1 + X) * T + (-1) * W)) = 0 := by
    linear_combination (512 * X ^ 12) * hG + (512 * X ^ 12) * hT + (0) * hW
  have := (mul_eq_zero.mp hm).resolve_left nz_cg
  linear_combination this

set_option maxHeartbeats 1600000 in
lemma e1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hW : W ^ 2 = 1 - 2 * X ^ 2 - 3 * X ^ 4) (hG : 8 * X ^ 4 * G = (1 - X - T) ^ 2 + 2 * (1 - X ^ 2 - W)) : (2 - 4 * X - 10 * X ^ 2 + 8 * X ^ 3 + 6 * X ^ 4 + 12 * X ^ 5 + 18 * X ^ 6) * derivative ℚ ((4 * X ^ 4) * G - (2 - 2 * X - 2 * X ^ 2)) = (4 - 20 * X ^ 2 + 12 * X ^ 4 + 36 * X ^ 6) * T + (4 * X - 8 * X ^ 2 - 24 * X ^ 4 - 36 * X ^ 5) * W := by
  have h := mod_d0 T W ((4 * X ^ 4) * G - (2 - 2 * X - 2 * X ^ 2)) (-1 + X) (-1) (1) (0) dal0 dbe0 (e0 T W G hT hW hG)
  linear_combination (2 - 4 * X - 10 * X ^ 2 + 8 * X ^ 3 + 6 * X ^ 4 + 12 * X ^ 5 + 18 * X ^ 6) * h + (-1 + X) * hW1 T W G hT hW hG + (-1) * hU1 T W G hT hW hG

set_option maxHeartbeats 1600000 in
lemma e2 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hW : W ^ 2 = 1 - 2 * X ^ 2 - 3 * X ^ 4) (hG : 8 * X ^ 4 * G = (1 - X - T) ^ 2 + 2 * (1 - X ^ 2 - W)) : (2 - 4 * X - 10 * X ^ 2 + 8 * X ^ 3 + 6 * X ^ 4 + 12 * X ^ 5 + 18 * X ^ 6) * ((-4 - 20 * X + 24 * X ^ 2 + 24 * X ^ 3 + 60 * X ^ 4 + 108 * X ^ 5) * derivative ℚ ((4 * X ^ 4) * G - (2 - 2 * X - 2 * X ^ 2)) + (2 - 4 * X - 10 * X ^ 2 + 8 * X ^ 3 + 6 * X ^ 4 + 12 * X ^ 5 + 18 * X ^ 6) * derivative ℚ (derivative ℚ ((4 * X ^ 4) * G - (2 - 2 * X - 2 * X ^ 2))))
    = (-8 - 104 * X + 216 * X ^ 2 + 664 * X ^ 3 - 592 * X ^ 4 - 528 * X ^ 5 - 1104 * X ^ 6 - 3024 * X ^ 7 + 2520 * X ^ 8 + 2808 * X ^ 9 + 2808 * X ^ 10 + 4536 * X ^ 11) * T + (8 - 48 * X + 8 * X ^ 2 + 64 * X ^ 3 - 144 * X ^ 4 + 1824 * X ^ 5 + 816 * X ^ 6 - 2880 * X ^ 7 - 2808 * X ^ 8 - 5616 * X ^ 9 - 4536 * X ^ 10) * W := by
  have h := mod_d T W ((4 * X ^ 4) * G - (2 - 2 * X - 2 * X ^ 2)) (2 - 4 * X - 10 * X ^ 2 + 8 * X ^ 3 + 6 * X ^ 4 + 12 * X ^ 5 + 18 * X ^ 6) (-4 - 20 * X + 24 * X ^ 2 + 24 * X ^ 3 + 60 * X ^ 4 + 108 * X ^ 5) (-2 - 6 * X + 4 * X ^ 2 + 12 * X ^ 3 + 6 * X ^ 4 + 18 * X ^ 5) (0) (0) (-4 * X + 8 * X ^ 2 + 24 * X ^ 4 + 36 * X ^ 5)
    (4 - 20 * X ^ 2 + 12 * X ^ 4 + 36 * X ^ 6) (4 * X - 8 * X ^ 2 - 24 * X ^ 4 - 36 * X ^ 5) (-40 * X + 48 * X ^ 3 + 216 * X ^ 5) (4 - 16 * X - 96 * X ^ 3 - 180 * X ^ 4) dM da1 db1 (hW1 T W G hT hW hG) (hU1 T W G hT hW hG) (e1 T W G hT hW hG)
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma ode2 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hW : W ^ 2 = 1 - 2 * X ^ 2 - 3 * X ^ 4) (hG : 8 * X ^ 4 * G = (1 - X - T) ^ 2 + 2 * (1 - X ^ 2 - W)) : (1 - 3 * X - 5 * X ^ 2 + 11 * X ^ 3 + 22 * X ^ 4 - 10 * X ^ 5 - 62 * X ^ 6 - 6 * X ^ 7 + 9 * X ^ 8 + 45 * X ^ 9 + 99 * X ^ 10 + 27 * X ^ 11) * derivative ℚ (derivative ℚ ((4 * X ^ 4) * G - (2 - 2 * X - 2 * X ^ 2))) + (-2 * X + 6 * X ^ 2 - 52 * X ^ 3 + 44 * X ^ 4 + 192 * X ^ 5 - 48 * X ^ 6 - 108 * X ^ 7 - 108 * X ^ 8 - 126 * X ^ 9 - 54 * X ^ 10) * derivative ℚ ((4 * X ^ 4) * G - (2 - 2 * X - 2 * X ^ 2))
    + (2 - 6 * X + 12 * X ^ 2 - 44 * X ^ 3 - 120 * X ^ 4 + 144 * X ^ 5 + 180 * X ^ 6 + 108 * X ^ 7 + 54 * X ^ 8 + 54 * X ^ 9) * ((4 * X ^ 4) * G - (2 - 2 * X - 2 * X ^ 2)) = 0 := by
  have hm : (X ^ 0 * (16 - 32 * X - 80 * X ^ 2 + 64 * X ^ 3 + 48 * X ^ 4 + 96 * X ^ 5 + 144 * X ^ 6)) * ((1 - 3 * X - 5 * X ^ 2 + 11 * X ^ 3 + 22 * X ^ 4 - 10 * X ^ 5 - 62 * X ^ 6 - 6 * X ^ 7 + 9 * X ^ 8 + 45 * X ^ 9 + 99 * X ^ 10 + 27 * X ^ 11) * derivative ℚ (derivative ℚ ((4 * X ^ 4) * G - (2 - 2 * X - 2 * X ^ 2))) + (-2 * X + 6 * X ^ 2 - 52 * X ^ 3 + 44 * X ^ 4 + 192 * X ^ 5 - 48 * X ^ 6 - 108 * X ^ 7 - 108 * X ^ 8 - 126 * X ^ 9 - 54 * X ^ 10) * derivative ℚ ((4 * X ^ 4) * G - (2 - 2 * X - 2 * X ^ 2))
      + (2 - 6 * X + 12 * X ^ 2 - 44 * X ^ 3 - 120 * X ^ 4 + 144 * X ^ 5 + 180 * X ^ 6 + 108 * X ^ 7 + 54 * X ^ 8 + 54 * X ^ 9) * ((4 * X ^ 4) * G - (2 - 2 * X - 2 * X ^ 2))) = 0 := by
    linear_combination (32 - 160 * X + 224 * X ^ 2 - 480 * X ^ 3 - 1760 * X ^ 4 + 10336 * X ^ 5 + 5344 * X ^ 6 - 25056 * X ^ 7 - 16032 * X ^ 8 - 8928 * X ^ 9 + 6048 * X ^ 10 + 42336 * X ^ 11 + 42336 * X ^ 12 + 23328 * X ^ 13 + 12960 * X ^ 14 + 7776 * X ^ 15) * e0 T W G hT hW hG + (16 + 48 * X - 160 * X ^ 2 - 608 * X ^ 3 + 384 * X ^ 4 + 2496 * X ^ 5 + 96 * X ^ 6 - 672 * X ^ 7 - 2448 * X ^ 8 - 5616 * X ^ 9 - 1728 * X ^ 10) * e1 T W G hT hW hG + (4 - 4 * X - 8 * X ^ 2 - 8 * X ^ 3 + 36 * X ^ 4 + 12 * X ^ 5) * e2 T W G hT hW hG
  exact (mul_eq_zero.mp hm).resolve_left nz_c

set_option maxHeartbeats 1600000 in
lemma dH_eq (G : PowerSeries ℚ) : derivative ℚ ((4 * X ^ 4) * G - (2 - 2 * X - 2 * X ^ 2))
    = (16 * X ^ 3) * G + (4 * X ^ 4) * derivative ℚ G - (-2 - 4 * X) := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma ddH_eq (G : PowerSeries ℚ) : derivative ℚ (derivative ℚ ((4 * X ^ 4) * G - (2 - 2 * X - 2 * X ^ 2)))
    = (48 * X ^ 2) * G + (32 * X ^ 3) * derivative ℚ G + (4 * X ^ 4) * derivative ℚ (derivative ℚ G) - (-4) := by
  rw [dH_eq]
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma hZ (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hW : W ^ 2 = 1 - 2 * X ^ 2 - 3 * X ^ 4) (hG : 8 * X ^ 4 * G = (1 - X - T) ^ 2 + 2 * (1 - X ^ 2 - W)) : (48 * X ^ 2 - 144 * X ^ 3 - 264 * X ^ 4 + 600 * X ^ 5 + 272 * X ^ 6 + 48 * X ^ 7 - 384 * X ^ 8 - 480 * X ^ 9 - 576 * X ^ 10 + 864 * X ^ 11 + 2952 * X ^ 12 + 648 * X ^ 13) * G + (32 * X ^ 3 - 96 * X ^ 4 - 168 * X ^ 5 + 376 * X ^ 6 + 496 * X ^ 7 - 144 * X ^ 8 - 1216 * X ^ 9 - 384 * X ^ 10 - 144 * X ^ 11 + 1008 * X ^ 12 + 2664 * X ^ 13 + 648 * X ^ 14) * derivative ℚ G + (4 * X ^ 4 - 12 * X ^ 5 - 20 * X ^ 6 + 44 * X ^ 7 + 88 * X ^ 8 - 40 * X ^ 9 - 248 * X ^ 10 - 24 * X ^ 11 + 36 * X ^ 12 + 180 * X ^ 13 + 396 * X ^ 14 + 108 * X ^ 15) * derivative ℚ (derivative ℚ G) = 48 * X ^ 2 - 64 * X ^ 3 - 144 * X ^ 4 + 96 * X ^ 5 - 112 * X ^ 6 + 144 * X ^ 8 + 288 * X ^ 9 := by
  have h := ode2 T W G hT hW hG
  rw [ddH_eq, dH_eq] at h
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma hT3 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hW : W ^ 2 = 1 - 2 * X ^ 2 - 3 * X ^ 4) (hG : 8 * X ^ 4 * G = (1 - X - T) ^ 2 + 2 * (1 - X ^ 2 - W)) : (1152 - 1320 * X + 3372 * X ^ 2 - 13548 * X ^ 3 + 3516 * X ^ 4 - 13200 * X ^ 5 - 16596 * X ^ 6 + 88452 * X ^ 7 + 33804 * X ^ 8) * G + (-972 * X + 4920 * X ^ 2 + 8748 * X ^ 3 - 32772 * X ^ 4 - 1092 * X ^ 5 - 8016 * X ^ 6 - 8748 * X ^ 7 + 101916 * X ^ 8 + 44064 * X ^ 9) * derivative ℚ G + (-774 * X ^ 2 + 2790 * X ^ 3 + 3396 * X ^ 4 - 12654 * X ^ 5 - 1956 * X ^ 6 + 306 * X ^ 7 + 396 * X ^ 8 + 25686 * X ^ 9 + 12474 * X ^ 10) * derivative ℚ (derivative ℚ G) + (-87 * X ^ 3 + 290 * X ^ 4 + 298 * X ^ 5 - 1118 * X ^ 6 - 272 * X ^ 7 + 206 * X ^ 8 + 198 * X ^ 9 + 1614 * X ^ 10 + 855 * X ^ 11) * derivative ℚ (derivative ℚ (derivative ℚ G)) - (1152 - 1140 * X - 48 * X ^ 2 - 708 * X ^ 3 + 5904 * X ^ 4) = 0 := by
  have h0 := hZ T W G hT hW hG
  have hp : (48 * X ^ 2 - 144 * X ^ 3 - 264 * X ^ 4 + 600 * X ^ 5 + 272 * X ^ 6 + 48 * X ^ 7 - 384 * X ^ 8 - 480 * X ^ 9 - 576 * X ^ 10 + 864 * X ^ 11 + 2952 * X ^ 12 + 648 * X ^ 13) * G + (32 * X ^ 3 - 96 * X ^ 4 - 168 * X ^ 5 + 376 * X ^ 6 + 496 * X ^ 7 - 144 * X ^ 8 - 1216 * X ^ 9 - 384 * X ^ 10 - 144 * X ^ 11 + 1008 * X ^ 12 + 2664 * X ^ 13 + 648 * X ^ 14) * derivative ℚ G + (4 * X ^ 4 - 12 * X ^ 5 - 20 * X ^ 6 + 44 * X ^ 7 + 88 * X ^ 8 - 40 * X ^ 9 - 248 * X ^ 10 - 24 * X ^ 11 + 36 * X ^ 12 + 180 * X ^ 13 + 396 * X ^ 14 + 108 * X ^ 15) * derivative ℚ (derivative ℚ G) + (0) * derivative ℚ (derivative ℚ (derivative ℚ G)) = 48 * X ^ 2 - 64 * X ^ 3 - 144 * X ^ 4 + 96 * X ^ 5 - 112 * X ^ 6 + 144 * X ^ 8 + 288 * X ^ 9 := by linear_combination h0
  have h1 := ord3_d G (48 * X ^ 2 - 144 * X ^ 3 - 264 * X ^ 4 + 600 * X ^ 5 + 272 * X ^ 6 + 48 * X ^ 7 - 384 * X ^ 8 - 480 * X ^ 9 - 576 * X ^ 10 + 864 * X ^ 11 + 2952 * X ^ 12 + 648 * X ^ 13) (96 * X - 432 * X ^ 2 - 1056 * X ^ 3 + 3000 * X ^ 4 + 1632 * X ^ 5 + 336 * X ^ 6 - 3072 * X ^ 7 - 4320 * X ^ 8 - 5760 * X ^ 9 + 9504 * X ^ 10 + 35424 * X ^ 11 + 8424 * X ^ 12) (32 * X ^ 3 - 96 * X ^ 4 - 168 * X ^ 5 + 376 * X ^ 6 + 496 * X ^ 7 - 144 * X ^ 8 - 1216 * X ^ 9 - 384 * X ^ 10 - 144 * X ^ 11 + 1008 * X ^ 12 + 2664 * X ^ 13 + 648 * X ^ 14) (96 * X ^ 2 - 384 * X ^ 3 - 840 * X ^ 4 + 2256 * X ^ 5 + 3472 * X ^ 6 - 1152 * X ^ 7 - 10944 * X ^ 8 - 3840 * X ^ 9 - 1584 * X ^ 10 + 12096 * X ^ 11 + 34632 * X ^ 12 + 9072 * X ^ 13) (4 * X ^ 4 - 12 * X ^ 5 - 20 * X ^ 6 + 44 * X ^ 7 + 88 * X ^ 8 - 40 * X ^ 9 - 248 * X ^ 10 - 24 * X ^ 11 + 36 * X ^ 12 + 180 * X ^ 13 + 396 * X ^ 14 + 108 * X ^ 15) (16 * X ^ 3 - 60 * X ^ 4 - 120 * X ^ 5 + 308 * X ^ 6 + 704 * X ^ 7 - 360 * X ^ 8 - 2480 * X ^ 9 - 264 * X ^ 10 + 432 * X ^ 11 + 2340 * X ^ 12 + 5544 * X ^ 13 + 1620 * X ^ 14) (0) (0) (48 * X ^ 2 - 64 * X ^ 3 - 144 * X ^ 4 + 96 * X ^ 5 - 112 * X ^ 6 + 144 * X ^ 8 + 288 * X ^ 9) (96 * X - 192 * X ^ 2 - 576 * X ^ 3 + 480 * X ^ 4 - 672 * X ^ 5 + 1152 * X ^ 7 + 2592 * X ^ 8) dx0 dx1 dx2 dx3 dx4 hp
  have hm : (X ^ 2 * (4 - 4 * X - 8 * X ^ 2 - 8 * X ^ 3 + 36 * X ^ 4 + 12 * X ^ 5)) * ((1152 - 1320 * X + 3372 * X ^ 2 - 13548 * X ^ 3 + 3516 * X ^ 4 - 13200 * X ^ 5 - 16596 * X ^ 6 + 88452 * X ^ 7 + 33804 * X ^ 8) * G + (-972 * X + 4920 * X ^ 2 + 8748 * X ^ 3 - 32772 * X ^ 4 - 1092 * X ^ 5 - 8016 * X ^ 6 - 8748 * X ^ 7 + 101916 * X ^ 8 + 44064 * X ^ 9) * derivative ℚ G + (-774 * X ^ 2 + 2790 * X ^ 3 + 3396 * X ^ 4 - 12654 * X ^ 5 - 1956 * X ^ 6 + 306 * X ^ 7 + 396 * X ^ 8 + 25686 * X ^ 9 + 12474 * X ^ 10) * derivative ℚ (derivative ℚ G) + (-87 * X ^ 3 + 290 * X ^ 4 + 298 * X ^ 5 - 1118 * X ^ 6 - 272 * X ^ 7 + 206 * X ^ 8 + 198 * X ^ 9 + 1614 * X ^ 10 + 855 * X ^ 11) * derivative ℚ (derivative ℚ (derivative ℚ G)) - (1152 - 1140 * X - 48 * X ^ 2 - 708 * X ^ 3 + 5904 * X ^ 4)) = 0 := by
    linear_combination (270 - 411 * X - 609 * X ^ 2) * h0 + (-87 * X + 116 * X ^ 2 + 95 * X ^ 3) * h1
  exact (mul_eq_zero.mp hm).resolve_left nz_g

set_option maxHeartbeats 1600000 in
lemma hTC (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hW : W ^ 2 = 1 - 2 * X ^ 2 - 3 * X ^ 4) (hG : 8 * X ^ 4 * G = (1 - X - T) ^ 2 + 2 * (1 - X ^ 2 - W)) : C (1152 : ℚ) * (X ^ 0 * (G)) + C (-1320 : ℚ) * (X ^ 1 * (G)) + C (3372 : ℚ) * (X ^ 2 * (G)) + C (-13548 : ℚ) * (X ^ 3 * (G)) + C (3516 : ℚ) * (X ^ 4 * (G)) + C (-13200 : ℚ) * (X ^ 5 * (G)) + C (-16596 : ℚ) * (X ^ 6 * (G)) + C (88452 : ℚ) * (X ^ 7 * (G)) + C (33804 : ℚ) * (X ^ 8 * (G)) + C (-372 : ℚ) * (X ^ 0 * (X * derivative ℚ G)) + C (2710 : ℚ) * (X ^ 1 * (X * derivative ℚ G)) + C (5948 : ℚ) * (X ^ 2 * (X * derivative ℚ G)) + C (-22354 : ℚ) * (X ^ 3 * (X * derivative ℚ G)) + C (320 : ℚ) * (X ^ 4 * (X * derivative ℚ G)) + C (-7910 : ℚ) * (X ^ 5 * (X * derivative ℚ G)) + C (-8748 : ℚ) * (X ^ 6 * (X * derivative ℚ G)) + C (79458 : ℚ) * (X ^ 7 * (X * derivative ℚ G)) + C (33300 : ℚ) * (X ^ 8 * (X * derivative ℚ G)) + C (-513 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) + C (1920 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) + C (2502 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) + C (-9300 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ G))) + C (-1140 : ℚ) * (X ^ 4 * (X * derivative ℚ (X * derivative ℚ G))) + C (-312 : ℚ) * (X ^ 5 * (X * derivative ℚ (X * derivative ℚ G))) + C (-198 : ℚ) * (X ^ 6 * (X * derivative ℚ (X * derivative ℚ G))) + C (20844 : ℚ) * (X ^ 7 * (X * derivative ℚ (X * derivative ℚ G))) + C (9909 : ℚ) * (X ^ 8 * (X * derivative ℚ (X * derivative ℚ G))) + C (-87 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (290 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (298 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (-1118 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (-272 : ℚ) * (X ^ 4 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (206 : ℚ) * (X ^ 5 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (198 : ℚ) * (X ^ 6 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (1614 : ℚ) * (X ^ 7 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (855 : ℚ) * (X ^ 8 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) - (C (1152 : ℚ) * X ^ 0 + C (-1140 : ℚ) * X ^ 1 + C (-48 : ℚ) * X ^ 2 + C (-708 : ℚ) * X ^ 3 + C (5904 : ℚ) * X ^ 4) = 0 := by
  have h := hT3 T W G hT hW hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h + (-513 + 1920 * X + 2502 * X ^ 2 - 9300 * X ^ 3 - 1140 * X ^ 4 - 312 * X ^ 5 - 198 * X ^ 6 + 20844 * X ^ 7 + 9909 * X ^ 8) * theta2 G + (-87 + 290 * X + 298 * X ^ 2 - 1118 * X ^ 3 - 272 * X ^ 4 + 206 * X ^ 5 + 198 * X ^ 6 + 1614 * X ^ 7 + 855 * X ^ 8) * theta3 G

set_option maxHeartbeats 1600000 in
lemma hrec (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hW : W ^ 2 = 1 - 2 * X ^ 2 - 3 * X ^ 4) (hG : 8 * X ^ 4 * G = (1 - X - T) ^ 2 + 2 * (1 - X ^ 2 - W)) (N : ℕ) : ((1152) * ((N : ℚ) + 8) ^ 0 + (-372) * ((N : ℚ) + 8) ^ 1 + (-513) * ((N : ℚ) + 8) ^ 2 + (-87) * ((N : ℚ) + 8) ^ 3) * coeff (N + 8) G + ((-2400) * ((N : ℚ) + 8) ^ 0 + (-260) * ((N : ℚ) + 8) ^ 1 + (1050) * ((N : ℚ) + 8) ^ 2 + (290) * ((N : ℚ) + 8) ^ 3) * coeff (N + 7) G + ((-900) * ((N : ℚ) + 8) ^ 0 + (-484) * ((N : ℚ) + 8) ^ 1 + (714) * ((N : ℚ) + 8) ^ 2 + (298) * ((N : ℚ) + 8) ^ 3) * coeff (N + 6) G + ((3260) * ((N : ℚ) + 8) ^ 1 + (762) * ((N : ℚ) + 8) ^ 2 + (-1118) * ((N : ℚ) + 8) ^ 3) * coeff (N + 5) G + ((1404) * ((N : ℚ) + 8) ^ 0 + (-3616) * ((N : ℚ) + 8) ^ 1 + (2124) * ((N : ℚ) + 8) ^ 2 + (-272) * ((N : ℚ) + 8) ^ 3) * coeff (N + 4) G + ((-7200) * ((N : ℚ) + 8) ^ 0 + (10660) * ((N : ℚ) + 8) ^ 1 + (-3402) * ((N : ℚ) + 8) ^ 2 + (206) * ((N : ℚ) + 8) ^ 3) * coeff (N + 3) G + ((-14004) * ((N : ℚ) + 8) ^ 0 + (15012) * ((N : ℚ) + 8) ^ 1 + (-3762) * ((N : ℚ) + 8) ^ 2 + (198) * ((N : ℚ) + 8) ^ 3) * coeff (N + 2) G + ((24900) * ((N : ℚ) + 8) ^ 1 + (-13050) * ((N : ℚ) + 8) ^ 2 + (1614) * ((N : ℚ) + 8) ^ 3) * coeff (N + 1) G + ((-36180) * ((N : ℚ) + 8) ^ 0 + (38916) * ((N : ℚ) + 8) ^ 1 + (-10611) * ((N : ℚ) + 8) ^ 2 + (855) * ((N : ℚ) + 8) ^ 3) * coeff (N + 0) G = 0 := by
  have h := congrArg (coeff (N + 8)) (hTC T W G hT hW hG)
  have e0_0 : coeff (N + 8) (X ^ 0 * (G)) = ((N : ℚ) + 8) ^ 0 * coeff (N + 8) G := by
    rw [show N + 8 = N + 8 + 0 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e1_0 : coeff (N + 8) (X ^ 1 * (G)) = ((N : ℚ) + 7) ^ 0 * coeff (N + 7) G := by
    rw [show N + 8 = N + 7 + 1 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e2_0 : coeff (N + 8) (X ^ 2 * (G)) = ((N : ℚ) + 6) ^ 0 * coeff (N + 6) G := by
    rw [show N + 8 = N + 6 + 2 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e3_0 : coeff (N + 8) (X ^ 3 * (G)) = ((N : ℚ) + 5) ^ 0 * coeff (N + 5) G := by
    rw [show N + 8 = N + 5 + 3 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e4_0 : coeff (N + 8) (X ^ 4 * (G)) = ((N : ℚ) + 4) ^ 0 * coeff (N + 4) G := by
    rw [show N + 8 = N + 4 + 4 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e5_0 : coeff (N + 8) (X ^ 5 * (G)) = ((N : ℚ) + 3) ^ 0 * coeff (N + 3) G := by
    rw [show N + 8 = N + 3 + 5 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e6_0 : coeff (N + 8) (X ^ 6 * (G)) = ((N : ℚ) + 2) ^ 0 * coeff (N + 2) G := by
    rw [show N + 8 = N + 2 + 6 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e7_0 : coeff (N + 8) (X ^ 7 * (G)) = ((N : ℚ) + 1) ^ 0 * coeff (N + 1) G := by
    rw [show N + 8 = N + 1 + 7 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e8_0 : coeff (N + 8) (X ^ 8 * (G)) = ((N : ℚ) + 0) ^ 0 * coeff (N + 0) G := by
    rw [show N + 8 = N + 0 + 8 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e0_1 : coeff (N + 8) (X ^ 0 * (X * derivative ℚ G)) = ((N : ℚ) + 8) ^ 1 * coeff (N + 8) G := by
    rw [show N + 8 = N + 8 + 0 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e1_1 : coeff (N + 8) (X ^ 1 * (X * derivative ℚ G)) = ((N : ℚ) + 7) ^ 1 * coeff (N + 7) G := by
    rw [show N + 8 = N + 7 + 1 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e2_1 : coeff (N + 8) (X ^ 2 * (X * derivative ℚ G)) = ((N : ℚ) + 6) ^ 1 * coeff (N + 6) G := by
    rw [show N + 8 = N + 6 + 2 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e3_1 : coeff (N + 8) (X ^ 3 * (X * derivative ℚ G)) = ((N : ℚ) + 5) ^ 1 * coeff (N + 5) G := by
    rw [show N + 8 = N + 5 + 3 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e4_1 : coeff (N + 8) (X ^ 4 * (X * derivative ℚ G)) = ((N : ℚ) + 4) ^ 1 * coeff (N + 4) G := by
    rw [show N + 8 = N + 4 + 4 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e5_1 : coeff (N + 8) (X ^ 5 * (X * derivative ℚ G)) = ((N : ℚ) + 3) ^ 1 * coeff (N + 3) G := by
    rw [show N + 8 = N + 3 + 5 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e6_1 : coeff (N + 8) (X ^ 6 * (X * derivative ℚ G)) = ((N : ℚ) + 2) ^ 1 * coeff (N + 2) G := by
    rw [show N + 8 = N + 2 + 6 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e7_1 : coeff (N + 8) (X ^ 7 * (X * derivative ℚ G)) = ((N : ℚ) + 1) ^ 1 * coeff (N + 1) G := by
    rw [show N + 8 = N + 1 + 7 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e8_1 : coeff (N + 8) (X ^ 8 * (X * derivative ℚ G)) = ((N : ℚ) + 0) ^ 1 * coeff (N + 0) G := by
    rw [show N + 8 = N + 0 + 8 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e0_2 : coeff (N + 8) (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 8) ^ 2 * coeff (N + 8) G := by
    rw [show N + 8 = N + 8 + 0 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e1_2 : coeff (N + 8) (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 7) ^ 2 * coeff (N + 7) G := by
    rw [show N + 8 = N + 7 + 1 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e2_2 : coeff (N + 8) (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 6) ^ 2 * coeff (N + 6) G := by
    rw [show N + 8 = N + 6 + 2 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e3_2 : coeff (N + 8) (X ^ 3 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 5) ^ 2 * coeff (N + 5) G := by
    rw [show N + 8 = N + 5 + 3 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e4_2 : coeff (N + 8) (X ^ 4 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 4) ^ 2 * coeff (N + 4) G := by
    rw [show N + 8 = N + 4 + 4 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e5_2 : coeff (N + 8) (X ^ 5 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 3) ^ 2 * coeff (N + 3) G := by
    rw [show N + 8 = N + 3 + 5 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e6_2 : coeff (N + 8) (X ^ 6 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 2) ^ 2 * coeff (N + 2) G := by
    rw [show N + 8 = N + 2 + 6 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e7_2 : coeff (N + 8) (X ^ 7 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 1) ^ 2 * coeff (N + 1) G := by
    rw [show N + 8 = N + 1 + 7 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e8_2 : coeff (N + 8) (X ^ 8 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 0) ^ 2 * coeff (N + 0) G := by
    rw [show N + 8 = N + 0 + 8 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e0_3 : coeff (N + 8) (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 8) ^ 3 * coeff (N + 8) G := by
    rw [show N + 8 = N + 8 + 0 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e1_3 : coeff (N + 8) (X ^ 1 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 7) ^ 3 * coeff (N + 7) G := by
    rw [show N + 8 = N + 7 + 1 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e2_3 : coeff (N + 8) (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 6) ^ 3 * coeff (N + 6) G := by
    rw [show N + 8 = N + 6 + 2 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e3_3 : coeff (N + 8) (X ^ 3 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 5) ^ 3 * coeff (N + 5) G := by
    rw [show N + 8 = N + 5 + 3 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e4_3 : coeff (N + 8) (X ^ 4 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 4) ^ 3 * coeff (N + 4) G := by
    rw [show N + 8 = N + 4 + 4 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e5_3 : coeff (N + 8) (X ^ 5 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 3) ^ 3 * coeff (N + 3) G := by
    rw [show N + 8 = N + 3 + 5 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e6_3 : coeff (N + 8) (X ^ 6 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 2) ^ 3 * coeff (N + 2) G := by
    rw [show N + 8 = N + 2 + 6 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e7_3 : coeff (N + 8) (X ^ 7 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 1) ^ 3 * coeff (N + 1) G := by
    rw [show N + 8 = N + 1 + 7 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e8_3 : coeff (N + 8) (X ^ 8 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 0) ^ 3 * coeff (N + 0) G := by
    rw [show N + 8 = N + 0 + 8 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have s0 : coeff (N + 8) (X ^ 0 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s1 : coeff (N + 8) (X ^ 1 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s2 : coeff (N + 8) (X ^ 2 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s3 : coeff (N + 8) (X ^ 3 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s4 : coeff (N + 8) (X ^ 4 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [map_add, map_sub, coeff_C_mul, e0_0, e1_0, e2_0, e3_0, e4_0, e5_0, e6_0, e7_0, e8_0, e0_1, e1_1, e2_1, e3_1, e4_1, e5_1, e6_1, e7_1, e8_1, e0_2, e1_2, e2_2, e3_2, e4_2, e5_2, e6_2, e7_2, e8_2, e0_3, e1_3, e2_3, e3_3, e4_3, e5_3, e6_3, e7_3, e8_3, s0, s1, s2, s3, s4, map_zero, mul_zero, sub_zero, add_zero] at h
  linear_combination h

end OMA.P275207

theorem OMA.solution : type_of% @OMA.S_oeis_a275207.main := by
  intro T W G hT _ hW _ hG _ n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 8 := ⟨n - 8, by omega⟩
  have h := OMA.P275207.hrec T W G hT hW hG N
  have t1 : N + 8 - 1 = N + 7 := by omega
  have t2 : N + 8 - 2 = N + 6 := by omega
  have t3 : N + 8 - 3 = N + 5 := by omega
  have t4 : N + 8 - 4 = N + 4 := by omega
  have t5 : N + 8 - 5 = N + 3 := by omega
  have t6 : N + 8 - 6 = N + 2 := by omega
  have t7 : N + 8 - 7 = N + 1 := by omega
  have t8 : N + 8 - 8 = N + 0 := by omega
  simp only [t1, t2, t3, t4, t5, t6, t7, t8]
  push_cast
  linear_combination h
