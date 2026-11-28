import OMAStatements.S_oeis_a268600
import Mathlib

namespace OMA.P268600

open PowerSeries

lemma dOfNat (m : ℕ) [m.AtLeastTwo] : derivative ℚ (ofNat(m) : PowerSeries ℚ) = 0 := by
  rw [← Nat.cast_ofNat (R := PowerSeries ℚ)]
  exact Derivation.map_natCast _ _

lemma half (a : PowerSeries ℚ) (h : 2 * a = 0) : a = 0 := by
  have h2 : (2 : PowerSeries ℚ) ≠ 0 := by
    intro h
    have h' := congrArg constantCoeff h
    simp only [map_ofNat, map_zero] at h'
    norm_num at h'
  exact (mul_eq_zero.mp h).resolve_left h2

/-- Differentiating a relation H = a W + b U. -/
lemma mod_d0 (W U H a b a' b' : PowerSeries ℚ) (ha : derivative ℚ a = a') (hb : derivative ℚ b = b')
    (e0 : H = a * W + b * U) :
    derivative ℚ H = a' * W + a * derivative ℚ W + b' * U + b * derivative ℚ U := by
  have h := congrArg (derivative ℚ) e0
  simp only [map_add, Derivation.leibniz, smul_eq_mul] at h
  rw [ha, hb] at h
  linear_combination h

/-- Differentiating a relation in a two-dimensional module closed under the derivative. -/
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

lemma dDF : derivative ℚ (1 - 4 * X : PowerSeries ℚ) = -4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dDK : derivative ℚ (1 + 4 * X : PowerSeries ℚ) = 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dM : derivative ℚ (2 - 32 * X ^ 2 : PowerSeries ℚ) = -64 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dal0 : derivative ℚ (3 - 4 * X : PowerSeries ℚ) = -4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dbe0 : derivative ℚ (1 - 4 * X : PowerSeries ℚ) = -4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma da1 : derivative ℚ (-20 - 32 * X + 192 * X ^ 2 : PowerSeries ℚ) = -32 + 384 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma db1 : derivative ℚ (-4 - 32 * X + 192 * X ^ 2 : PowerSeries ℚ) = -32 + 384 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dD : derivative ℚ (6 - 32 * X + 32 * X ^ 2 : PowerSeries ℚ) = -32 + 64 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dDp : derivative ℚ (-32 + 64 * X : PowerSeries ℚ) = 64 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dP1 : derivative ℚ (2 - 8 * X : PowerSeries ℚ) = -8 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dP1p : derivative ℚ (-8 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma nz_cu : (-32 + 512 * X ^ 2 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_c : (X ^ 0 * (-32 + 512 * X ^ 2) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_cu

lemma nz_gu : (2 - 16 * X + 32 * X ^ 2 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_g : (X ^ 0 * (2 - 16 * X + 32 * X ^ 2) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_gu

lemma nz_cgu : (384 - 2048 * X + 2048 * X ^ 2 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_cg : (X ^ 0 * (384 - 2048 * X + 2048 * X ^ 2) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_cgu

lemma hF1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 1 + 4 * X) (hG : G * (2 * T * (4 - 2 * W)) = (4 - 2 * W) + 2 * T) : 2 * (1 - 4 * X) * derivative ℚ T = (-4) * T := by
  have hF' : T * T = 1 - 4 * X := by linear_combination hT
  have h := congrArg (derivative ℚ) hF'
  rw [Derivation.leibniz, dDF] at h
  simp only [smul_eq_mul] at h
  linear_combination T * h - 2 * derivative ℚ T * hT

lemma hK1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 1 + 4 * X) (hG : G * (2 * T * (4 - 2 * W)) = (4 - 2 * W) + 2 * T) : 2 * (1 + 4 * X) * derivative ℚ W = (4) * W := by
  have hK' : W * W = 1 + 4 * X := by linear_combination hW
  have h := congrArg (derivative ℚ) hK'
  rw [Derivation.leibniz, dDK] at h
  simp only [smul_eq_mul] at h
  linear_combination W * h - 2 * derivative ℚ W * hW

lemma hW1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 1 + 4 * X) (hG : G * (2 * T * (4 - 2 * W)) = (4 - 2 * W) + 2 * T) : (2 - 32 * X ^ 2) * derivative ℚ T = (-4 - 16 * X) * T + (0) * W := by
  linear_combination (1 + 4 * X) * hF1 T W G hT hW hG

lemma hU1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 1 + 4 * X) (hG : G * (2 * T * (4 - 2 * W)) = (4 - 2 * W) + 2 * T) : (2 - 32 * X ^ 2) * derivative ℚ W = (0) * T + (4 - 16 * X) * W := by
  linear_combination (1 - 4 * X) * hK1 T W G hT hW hG

/-- The generating function in the module spanned by 1, F and K. -/
lemma e0 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 1 + 4 * X) (hG : G * (2 * T * (4 - 2 * W)) = (4 - 2 * W) + 2 * T) : ((6 - 32 * X + 32 * X ^ 2) * G - (2 - 8 * X)) = (3 - 4 * X) * T + (1 - 4 * X) * W := by
  have hm : (X ^ 0 * (384 - 2048 * X + 2048 * X ^ 2)) * (((6 - 32 * X + 32 * X ^ 2) * G - (2 - 8 * X)) - ((3 - 4 * X) * T + (1 - 4 * X) * W)) = 0 := by
    linear_combination (384 * T + 192 * T * W - 2048 * X * T - 1024 * X * T * W + 2048 * X ^ 2 * T + 1024 * X ^ 2 * T * W) * hG + (768 - 3072 * G + 384 * W + 768 * W ^ 2 * G - 4096 * X + 16384 * X * G - 2048 * X * W - 4096 * X * W ^ 2 * G + 4096 * X ^ 2 - 16384 * X ^ 2 * G + 2048 * X ^ 2 * W + 4096 * X ^ 2 * W ^ 2 * G) * hT + (768 * G - 384 * T - 7168 * X * G + 2048 * X * T + 20480 * X ^ 2 * G - 2048 * X ^ 2 * T - 16384 * X ^ 3 * G) * hW
  have := (mul_eq_zero.mp hm).resolve_left nz_cg
  linear_combination this

lemma e1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 1 + 4 * X) (hG : G * (2 * T * (4 - 2 * W)) = (4 - 2 * W) + 2 * T) : (2 - 32 * X ^ 2) * derivative ℚ ((6 - 32 * X + 32 * X ^ 2) * G - (2 - 8 * X)) = (-20 - 32 * X + 192 * X ^ 2) * T + (-4 - 32 * X + 192 * X ^ 2) * W := by
  have h := mod_d0 T W ((6 - 32 * X + 32 * X ^ 2) * G - (2 - 8 * X)) (3 - 4 * X) (1 - 4 * X) (-4) (-4) dal0 dbe0 (e0 T W G hT hW hG)
  linear_combination (2 - 32 * X ^ 2) * h + (3 - 4 * X) * hW1 T W G hT hW hG + (1 - 4 * X) * hU1 T W G hT hW hG

lemma e2 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 1 + 4 * X) (hG : G * (2 * T * (4 - 2 * W)) = (4 - 2 * W) + 2 * T) : (2 - 32 * X ^ 2) * ((-64 * X) * derivative ℚ ((6 - 32 * X + 32 * X ^ 2) * G - (2 - 8 * X)) + (2 - 32 * X ^ 2) * derivative ℚ (derivative ℚ ((6 - 32 * X + 32 * X ^ 2) * G - (2 - 8 * X))))
    = (16 + 1216 * X + 768 * X ^ 2 - 15360 * X ^ 3) * T + (-80 + 704 * X + 2304 * X ^ 2 - 15360 * X ^ 3) * W := by
  have h := mod_d T W ((6 - 32 * X + 32 * X ^ 2) * G - (2 - 8 * X)) (2 - 32 * X ^ 2) (-64 * X) (-4 - 16 * X) (0) (0) (4 - 16 * X)
    (-20 - 32 * X + 192 * X ^ 2) (-4 - 32 * X + 192 * X ^ 2) (-32 + 384 * X) (-32 + 384 * X) dM da1 db1 (hW1 T W G hT hW hG) (hU1 T W G hT hW hG) (e1 T W G hT hW hG)
  linear_combination h

/-- The second-order equation of H. -/
lemma ode2 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 1 + 4 * X) (hG : G * (2 * T * (4 - 2 * W)) = (4 - 2 * W) + 2 * T) : (-1 + 16 * X - 32 * X ^ 2 - 256 * X ^ 3 + 768 * X ^ 4) * derivative ℚ (derivative ℚ ((6 - 32 * X + 32 * X ^ 2) * G - (2 - 8 * X))) + (-16 + 112 * X - 768 * X ^ 3) * derivative ℚ ((6 - 32 * X + 32 * X ^ 2) * G - (2 - 8 * X))
    + (-52 + 192 * X + 576 * X ^ 2) * ((6 - 32 * X + 32 * X ^ 2) * G - (2 - 8 * X)) = 0 := by
  have hm : (X ^ 0 * (-32 + 512 * X ^ 2)) * ((-1 + 16 * X - 32 * X ^ 2 - 256 * X ^ 3 + 768 * X ^ 4) * derivative ℚ (derivative ℚ ((6 - 32 * X + 32 * X ^ 2) * G - (2 - 8 * X))) + (-16 + 112 * X - 768 * X ^ 3) * derivative ℚ ((6 - 32 * X + 32 * X ^ 2) * G - (2 - 8 * X))
      + (-52 + 192 * X + 576 * X ^ 2) * ((6 - 32 * X + 32 * X ^ 2) * G - (2 - 8 * X))) = 0 := by
    linear_combination (1664 - 6144 * X - 45056 * X ^ 2 + 98304 * X ^ 3 + 294912 * X ^ 4) * e0 T W G hT hW hG + (256 - 1280 * X - 8192 * X ^ 2 + 36864 * X ^ 3) * e1 T W G hT hW hG + (8 - 128 * X + 384 * X ^ 2) * e2 T W G hT hW hG
  exact (mul_eq_zero.mp hm).resolve_left nz_c

lemma dH_eq (G : PowerSeries ℚ) : derivative ℚ ((6 - 32 * X + 32 * X ^ 2) * G - (2 - 8 * X))
    = (-32 + 64 * X) * G + (6 - 32 * X + 32 * X ^ 2) * derivative ℚ G - (-8) := by
  rw [map_sub, Derivation.leibniz, dD, dP1]
  simp only [smul_eq_mul]
  ring

lemma ddH_eq (G : PowerSeries ℚ) : derivative ℚ (derivative ℚ ((6 - 32 * X + 32 * X ^ 2) * G - (2 - 8 * X)))
    = (64) * G + (-64 + 128 * X) * derivative ℚ G + (6 - 32 * X + 32 * X ^ 2) * derivative ℚ (derivative ℚ G) - (0) := by
  rw [dH_eq, map_sub, map_add, Derivation.leibniz, Derivation.leibniz, dDp, dD, dP1p]
  simp only [smul_eq_mul]
  ring

/-- The derived differential equation of G. -/
lemma hZ (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 1 + 4 * X) (hG : G * (2 * T * (4 - 2 * W)) = (4 - 2 * W) + 2 * T) : (136 - 768 * X + 768 * X ^ 2 - 4096 * X ^ 3 + 18432 * X ^ 4) * G + (-32 + 32 * X + 11264 * X ^ 3 - 57344 * X ^ 4 + 73728 * X ^ 5) * derivative ℚ G + (-6 + 128 * X - 736 * X ^ 2 + 11776 * X ^ 4 - 32768 * X ^ 5 + 24576 * X ^ 6) * derivative ℚ (derivative ℚ G) = 24 - 96 * X - 384 * X ^ 2 + 1536 * X ^ 3 := by
  have h := ode2 T W G hT hW hG
  rw [ddH_eq, dH_eq] at h
  linear_combination h

/-- The differential equation in the form of the stated recurrence. -/
lemma hT3 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 1 + 4 * X) (hG : G * (2 * T * (4 - 2 * W)) = (4 - 2 * W) + 2 * T) : (68 * X ^ 2 + 160 * X ^ 3 + 576 * X ^ 4) * G + (-16 * X ^ 2 - 112 * X ^ 3 - 640 * X ^ 4 + 2304 * X ^ 5) * derivative ℚ G + (-3 * X ^ 2 + 40 * X ^ 3 - 640 * X ^ 5 + 768 * X ^ 6) * derivative ℚ (derivative ℚ G) - (12 * X ^ 2 + 48 * X ^ 3) = 0 := by
  have h0 := hZ T W G hT hW hG
  have hm : (X ^ 0 * (2 - 16 * X + 32 * X ^ 2)) * ((68 * X ^ 2 + 160 * X ^ 3 + 576 * X ^ 4) * G + (-16 * X ^ 2 - 112 * X ^ 3 - 640 * X ^ 4 + 2304 * X ^ 5) * derivative ℚ G + (-3 * X ^ 2 + 40 * X ^ 3 - 640 * X ^ 5 + 768 * X ^ 6) * derivative ℚ (derivative ℚ G) - (12 * X ^ 2 + 48 * X ^ 3)) = 0 := by
    linear_combination (X ^ 2) * h0
  exact (mul_eq_zero.mp hm).resolve_left nz_g

lemma hTC (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 1 + 4 * X) (hG : G * (2 * T * (4 - 2 * W)) = (4 - 2 * W) + 2 * T) : C (68 : ℚ) * (X ^ 2 * (G)) + C (160 : ℚ) * (X ^ 3 * (G)) + C (576 : ℚ) * (X ^ 4 * (G)) + C (3 : ℚ) * (X ^ 0 * (X * derivative ℚ G)) + C (-56 : ℚ) * (X ^ 1 * (X * derivative ℚ G)) + C (-112 : ℚ) * (X ^ 2 * (X * derivative ℚ G)) + C (1536 : ℚ) * (X ^ 4 * (X * derivative ℚ G)) + C (-3 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) + C (40 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) + C (-640 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ G))) + C (768 : ℚ) * (X ^ 4 * (X * derivative ℚ (X * derivative ℚ G))) - (C (12 : ℚ) * X ^ 2 + C (48 : ℚ) * X ^ 3) = 0 := by
  have h := hT3 T W G hT hW hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h + (-3 + 40 * X - 640 * X ^ 3 + 768 * X ^ 4) * theta2 G

lemma hrec (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 1 + 4 * X) (hG : G * (2 * T * (4 - 2 * W)) = (4 - 2 * W) + 2 * T) (N : ℕ) : ((3) * ((N : ℚ) + 4) ^ 1 + (-3) * ((N : ℚ) + 4) ^ 2) * coeff (N + 4) G + ((96) * ((N : ℚ) + 4) ^ 0 + (-136) * ((N : ℚ) + 4) ^ 1 + (40) * ((N : ℚ) + 4) ^ 2) * coeff (N + 3) G + ((292) * ((N : ℚ) + 4) ^ 0 + (-112) * ((N : ℚ) + 4) ^ 1) * coeff (N + 2) G + ((-5600) * ((N : ℚ) + 4) ^ 0 + (3840) * ((N : ℚ) + 4) ^ 1 + (-640) * ((N : ℚ) + 4) ^ 2) * coeff (N + 1) G + ((6720) * ((N : ℚ) + 4) ^ 0 + (-4608) * ((N : ℚ) + 4) ^ 1 + (768) * ((N : ℚ) + 4) ^ 2) * coeff (N + 0) G = 0 := by
  have h := congrArg (coeff (N + 4)) (hTC T W G hT hW hG)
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
  have e3_2 : coeff (N + 4) (X ^ 3 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 1) ^ 2 * coeff (N + 1) G := by
    rw [show N + 4 = N + 1 + 3 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e4_2 : coeff (N + 4) (X ^ 4 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 0) ^ 2 * coeff (N + 0) G := by
    rw [show N + 4 = N + 0 + 4 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have s2 : coeff (N + 4) (X ^ 2 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s3 : coeff (N + 4) (X ^ 3 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [map_add, map_sub, coeff_C_mul, e2_0, e3_0, e4_0, e0_1, e1_1, e2_1, e4_1, e0_2, e1_2, e3_2, e4_2, s2, s3, map_zero, mul_zero, sub_zero, add_zero] at h
  linear_combination h

end OMA.P268600

theorem OMA.solution : type_of% @OMA.S_oeis_a268600.main := by
  intro T W G hT _ hW _ hG _ n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 4 := ⟨n - 4, by omega⟩
  have h := OMA.P268600.hrec T W G hT hW hG N
  have t1 : N + 4 - 1 = N + 3 := by omega
  have t2 : N + 4 - 2 = N + 2 := by omega
  have t3 : N + 4 - 3 = N + 1 := by omega
  have t4 : N + 4 - 4 = N + 0 := by omega
  simp only [t1, t2, t3, t4]
  push_cast
  linear_combination h
