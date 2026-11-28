import OMAStatements.S_oeis_a071684
import Mathlib

namespace OMA.P071684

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

lemma dDK : derivative ℚ (1 + 4 * X ^ 2 : PowerSeries ℚ) = 8 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dM : derivative ℚ (2 - 8 * X + 8 * X ^ 2 - 32 * X ^ 3 : PowerSeries ℚ) = -8 + 16 * X - 96 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dal0 : derivative ℚ (-1 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dbe0 : derivative ℚ (1 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma da1 : derivative ℚ (4 + 16 * X ^ 2 : PowerSeries ℚ) = 32 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma db1 : derivative ℚ (8 * X - 32 * X ^ 2 : PowerSeries ℚ) = 8 - 64 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dD : derivative ℚ (4 * X : PowerSeries ℚ) = 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dDp : derivative ℚ (4 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dP1 : derivative ℚ (-2 * X : PowerSeries ℚ) = -2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dP1p : derivative ℚ (-2 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dx0 : derivative ℚ (-16 + 48 * X - 96 * X ^ 2 : PowerSeries ℚ) = 48 - 192 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dx1 : derivative ℚ (8 - 32 * X - 128 * X ^ 3 - 384 * X ^ 4 + 384 * X ^ 5 : PowerSeries ℚ) = -32 - 384 * X ^ 2 - 1536 * X ^ 3 + 1920 * X ^ 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dx2 : derivative ℚ (4 * X - 8 * X ^ 2 - 32 * X ^ 3 + 32 * X ^ 4 - 192 * X ^ 5 + 256 * X ^ 6 : PowerSeries ℚ) = 4 - 16 * X - 96 * X ^ 2 + 128 * X ^ 3 - 960 * X ^ 4 + 1536 * X ^ 5 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dx3 : derivative ℚ (0 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dx4 : derivative ℚ (8 - 24 * X + 48 * X ^ 2 : PowerSeries ℚ) = -24 + 96 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma nz_cu : (-16 + 64 * X - 64 * X ^ 2 + 256 * X ^ 3 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_c : (X ^ 0 * (-16 + 64 * X - 64 * X ^ 2 + 256 * X ^ 3) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_cu

lemma nz_gu : (-4 - 8 * X + 16 * X ^ 2 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_g : (X ^ 0 * (-4 - 8 * X + 16 * X ^ 2) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_gu

lemma nz_cgu : (64 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_cg : (X ^ 3 * (64) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_cgu

lemma hF1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 1 + 4 * X ^ 2) (hG : 4 * X * G = W - T - 2 * X) : 2 * (1 - 4 * X) * derivative ℚ T = (-4) * T := by
  have hF' : T * T = 1 - 4 * X := by linear_combination hT
  have h := congrArg (derivative ℚ) hF'
  rw [Derivation.leibniz, dDF] at h
  simp only [smul_eq_mul] at h
  linear_combination T * h - 2 * derivative ℚ T * hT

lemma hK1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 1 + 4 * X ^ 2) (hG : 4 * X * G = W - T - 2 * X) : 2 * (1 + 4 * X ^ 2) * derivative ℚ W = (8 * X) * W := by
  have hK' : W * W = 1 + 4 * X ^ 2 := by linear_combination hW
  have h := congrArg (derivative ℚ) hK'
  rw [Derivation.leibniz, dDK] at h
  simp only [smul_eq_mul] at h
  linear_combination W * h - 2 * derivative ℚ W * hW

lemma hW1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 1 + 4 * X ^ 2) (hG : 4 * X * G = W - T - 2 * X) : (2 - 8 * X + 8 * X ^ 2 - 32 * X ^ 3) * derivative ℚ T = (-4 - 16 * X ^ 2) * T + (0) * W := by
  linear_combination (1 + 4 * X ^ 2) * hF1 T W G hT hW hG

lemma hU1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 1 + 4 * X ^ 2) (hG : 4 * X * G = W - T - 2 * X) : (2 - 8 * X + 8 * X ^ 2 - 32 * X ^ 3) * derivative ℚ W = (0) * T + (8 * X - 32 * X ^ 2) * W := by
  linear_combination (1 - 4 * X) * hK1 T W G hT hW hG

/-- The generating function in the module spanned by 1, F and K. -/
lemma e0 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 1 + 4 * X ^ 2) (hG : 4 * X * G = W - T - 2 * X) : ((4 * X) * G - (-2 * X)) = (-1) * T + (1) * W := by
  have hm : (X ^ 3 * (64)) * (((4 * X) * G - (-2 * X)) - ((-1) * T + (1) * W)) = 0 := by
    linear_combination (64 * X ^ 3) * hG + (0) * hT + (0) * hW
  have := (mul_eq_zero.mp hm).resolve_left nz_cg
  linear_combination this

lemma e1 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 1 + 4 * X ^ 2) (hG : 4 * X * G = W - T - 2 * X) : (2 - 8 * X + 8 * X ^ 2 - 32 * X ^ 3) * derivative ℚ ((4 * X) * G - (-2 * X)) = (4 + 16 * X ^ 2) * T + (8 * X - 32 * X ^ 2) * W := by
  have h := mod_d0 T W ((4 * X) * G - (-2 * X)) (-1) (1) (0) (0) dal0 dbe0 (e0 T W G hT hW hG)
  linear_combination (2 - 8 * X + 8 * X ^ 2 - 32 * X ^ 3) * h + (-1) * hW1 T W G hT hW hG + (1) * hU1 T W G hT hW hG

lemma e2 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 1 + 4 * X ^ 2) (hG : 4 * X * G = W - T - 2 * X) : (2 - 8 * X + 8 * X ^ 2 - 32 * X ^ 3) * ((-8 + 16 * X - 96 * X ^ 2) * derivative ℚ ((4 * X) * G - (-2 * X)) + (2 - 8 * X + 8 * X ^ 2 - 32 * X ^ 3) * derivative ℚ (derivative ℚ ((4 * X) * G - (-2 * X))))
    = (-16 + 64 * X - 384 * X ^ 2 + 256 * X ^ 3 - 1280 * X ^ 4) * T + (16 - 192 * X + 640 * X ^ 2 - 1280 * X ^ 3 + 3072 * X ^ 4) * W := by
  have h := mod_d T W ((4 * X) * G - (-2 * X)) (2 - 8 * X + 8 * X ^ 2 - 32 * X ^ 3) (-8 + 16 * X - 96 * X ^ 2) (-4 - 16 * X ^ 2) (0) (0) (8 * X - 32 * X ^ 2)
    (4 + 16 * X ^ 2) (8 * X - 32 * X ^ 2) (32 * X) (8 - 64 * X) dM da1 db1 (hW1 T W G hT hW hG) (hU1 T W G hT hW hG) (e1 T W G hT hW hG)
  linear_combination h

/-- The second-order equation of H. -/
lemma ode2 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 1 + 4 * X ^ 2) (hG : 4 * X * G = W - T - 2 * X) : (1 - 2 * X - 8 * X ^ 2 + 8 * X ^ 3 - 48 * X ^ 4 + 64 * X ^ 5) * derivative ℚ (derivative ℚ ((4 * X) * G - (-2 * X))) + (-4 + 16 * X - 48 * X ^ 2 - 32 * X ^ 4) * derivative ℚ ((4 * X) * G - (-2 * X))
    + (-4 + 24 * X + 32 * X ^ 3) * ((4 * X) * G - (-2 * X)) = 0 := by
  have hm : (X ^ 0 * (-16 + 64 * X - 64 * X ^ 2 + 256 * X ^ 3)) * ((1 - 2 * X - 8 * X ^ 2 + 8 * X ^ 3 - 48 * X ^ 4 + 64 * X ^ 5) * derivative ℚ (derivative ℚ ((4 * X) * G - (-2 * X))) + (-4 + 16 * X - 48 * X ^ 2 - 32 * X ^ 4) * derivative ℚ ((4 * X) * G - (-2 * X))
      + (-4 + 24 * X + 32 * X ^ 3) * ((4 * X) * G - (-2 * X))) = 0 := by
    linear_combination (64 - 640 * X + 1792 * X ^ 2 - 3072 * X ^ 3 + 8192 * X ^ 4 - 2048 * X ^ 5 + 8192 * X ^ 6) * e0 T W G hT hW hG + (-128 * X + 256 * X ^ 2 - 1024 * X ^ 3 + 1792 * X ^ 4) * e1 T W G hT hW hG + (-4 - 8 * X + 16 * X ^ 2) * e2 T W G hT hW hG
  exact (mul_eq_zero.mp hm).resolve_left nz_c

lemma dH_eq (G : PowerSeries ℚ) : derivative ℚ ((4 * X) * G - (-2 * X))
    = (4) * G + (4 * X) * derivative ℚ G - (-2) := by
  rw [map_sub, Derivation.leibniz, dD, dP1]
  simp only [smul_eq_mul]
  ring

lemma ddH_eq (G : PowerSeries ℚ) : derivative ℚ (derivative ℚ ((4 * X) * G - (-2 * X)))
    = (0) * G + (8) * derivative ℚ G + (4 * X) * derivative ℚ (derivative ℚ G) - (0) := by
  rw [dH_eq, map_sub, map_add, Derivation.leibniz, Derivation.leibniz, dDp, dD, dP1p]
  simp only [smul_eq_mul]
  ring

/-- The derived differential equation of G. -/
lemma hZ (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 1 + 4 * X ^ 2) (hG : 4 * X * G = W - T - 2 * X) : (-16 + 48 * X - 96 * X ^ 2) * G + (8 - 32 * X - 128 * X ^ 3 - 384 * X ^ 4 + 384 * X ^ 5) * derivative ℚ G + (4 * X - 8 * X ^ 2 - 32 * X ^ 3 + 32 * X ^ 4 - 192 * X ^ 5 + 256 * X ^ 6) * derivative ℚ (derivative ℚ G) = 8 - 24 * X + 48 * X ^ 2 := by
  have h := ode2 T W G hT hW hG
  rw [ddH_eq, dH_eq] at h
  linear_combination h

/-- The differential equation in the form of the stated recurrence. -/
lemma hT3 (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 1 + 4 * X ^ 2) (hG : 4 * X * G = W - T - 2 * X) : (108 * X - 12 * X ^ 2) * G + (-54 * X + 120 * X ^ 3 + 24 * X ^ 4 - 3552 * X ^ 5) * derivative ℚ G + (3 * X ^ 2 - 24 * X ^ 3 - 360 * X ^ 4 + 24 * X ^ 5 - 4368 * X ^ 6) * derivative ℚ (derivative ℚ G) + (10 * X ^ 3 + 10 * X ^ 4 - 160 * X ^ 5 + 40 * X ^ 6 - 800 * X ^ 7) * derivative ℚ (derivative ℚ (derivative ℚ G)) - (-54 * X + 6 * X ^ 2) = 0 := by
  have h0 := hZ T W G hT hW hG
  have hp : (-16 + 48 * X - 96 * X ^ 2) * G + (8 - 32 * X - 128 * X ^ 3 - 384 * X ^ 4 + 384 * X ^ 5) * derivative ℚ G + (4 * X - 8 * X ^ 2 - 32 * X ^ 3 + 32 * X ^ 4 - 192 * X ^ 5 + 256 * X ^ 6) * derivative ℚ (derivative ℚ G) + (0) * derivative ℚ (derivative ℚ (derivative ℚ G)) = 8 - 24 * X + 48 * X ^ 2 := by linear_combination h0
  have h1 := ord3_d G (-16 + 48 * X - 96 * X ^ 2) (48 - 192 * X) (8 - 32 * X - 128 * X ^ 3 - 384 * X ^ 4 + 384 * X ^ 5) (-32 - 384 * X ^ 2 - 1536 * X ^ 3 + 1920 * X ^ 4) (4 * X - 8 * X ^ 2 - 32 * X ^ 3 + 32 * X ^ 4 - 192 * X ^ 5 + 256 * X ^ 6) (4 - 16 * X - 96 * X ^ 2 + 128 * X ^ 3 - 960 * X ^ 4 + 1536 * X ^ 5) (0) (0) (8 - 24 * X + 48 * X ^ 2) (-24 + 96 * X) dx0 dx1 dx2 dx3 dx4 hp
  have hm : (X ^ 0 * (-4 - 8 * X + 16 * X ^ 2)) * ((108 * X - 12 * X ^ 2) * G + (-54 * X + 120 * X ^ 3 + 24 * X ^ 4 - 3552 * X ^ 5) * derivative ℚ G + (3 * X ^ 2 - 24 * X ^ 3 - 360 * X ^ 4 + 24 * X ^ 5 - 4368 * X ^ 6) * derivative ℚ (derivative ℚ G) + (10 * X ^ 3 + 10 * X ^ 4 - 160 * X ^ 5 + 40 * X ^ 6 - 800 * X ^ 7) * derivative ℚ (derivative ℚ (derivative ℚ G)) - (-54 * X + 6 * X ^ 2)) = 0 := by
    linear_combination (27 * X + 102 * X ^ 2) * h0 + (-10 * X ^ 2 - 50 * X ^ 3) * h1
  exact (mul_eq_zero.mp hm).resolve_left nz_g

lemma hTC (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 1 + 4 * X ^ 2) (hG : 4 * X * G = W - T - 2 * X) : C (108 : ℚ) * (X ^ 1 * (G)) + C (-12 : ℚ) * (X ^ 2 * (G)) + C (-37 : ℚ) * (X ^ 0 * (X * derivative ℚ G)) + C (44 : ℚ) * (X ^ 1 * (X * derivative ℚ G)) + C (160 : ℚ) * (X ^ 2 * (X * derivative ℚ G)) + C (80 : ℚ) * (X ^ 3 * (X * derivative ℚ G)) + C (-784 : ℚ) * (X ^ 4 * (X * derivative ℚ G)) + C (-27 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) + C (-54 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) + C (120 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) + C (-96 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ G))) + C (-1968 : ℚ) * (X ^ 4 * (X * derivative ℚ (X * derivative ℚ G))) + C (10 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (10 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (-160 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (40 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (-800 : ℚ) * (X ^ 4 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) - (C (-54 : ℚ) * X ^ 1 + C (6 : ℚ) * X ^ 2) = 0 := by
  have h := hT3 T W G hT hW hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h + (-27 - 54 * X + 120 * X ^ 2 - 96 * X ^ 3 - 1968 * X ^ 4) * theta2 G + (10 + 10 * X - 160 * X ^ 2 + 40 * X ^ 3 - 800 * X ^ 4) * theta3 G

lemma hrec (T W G : PowerSeries ℚ) (hT : T ^ 2 = 1 - 4 * X) (hW : W ^ 2 = 1 + 4 * X ^ 2) (hG : 4 * X * G = W - T - 2 * X) (N : ℕ) : ((-37) * ((N : ℚ) + 4) ^ 1 + (-27) * ((N : ℚ) + 4) ^ 2 + (10) * ((N : ℚ) + 4) ^ 3) * coeff (N + 4) G + ((182) * ((N : ℚ) + 4) ^ 1 + (-84) * ((N : ℚ) + 4) ^ 2 + (10) * ((N : ℚ) + 4) ^ 3) * coeff (N + 3) G + ((1428) * ((N : ℚ) + 4) ^ 0 + (-2240) * ((N : ℚ) + 4) ^ 1 + (1080) * ((N : ℚ) + 4) ^ 2 + (-160) * ((N : ℚ) + 4) ^ 3) * coeff (N + 2) G + ((-2184) * ((N : ℚ) + 4) ^ 0 + (1736) * ((N : ℚ) + 4) ^ 1 + (-456) * ((N : ℚ) + 4) ^ 2 + (40) * ((N : ℚ) + 4) ^ 3) * coeff (N + 1) G + ((22848) * ((N : ℚ) + 4) ^ 0 + (-23440) * ((N : ℚ) + 4) ^ 1 + (7632) * ((N : ℚ) + 4) ^ 2 + (-800) * ((N : ℚ) + 4) ^ 3) * coeff (N + 0) G = 0 := by
  have h := congrArg (coeff (N + 4)) (hTC T W G hT hW hG)
  have e1_0 : coeff (N + 4) (X ^ 1 * (G)) = ((N : ℚ) + 3) ^ 0 * coeff (N + 3) G := by
    rw [show N + 4 = N + 3 + 1 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e2_0 : coeff (N + 4) (X ^ 2 * (G)) = ((N : ℚ) + 2) ^ 0 * coeff (N + 2) G := by
    rw [show N + 4 = N + 2 + 2 from rfl, coeff_X_pow_mul]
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
  simp only [map_add, map_sub, coeff_C_mul, e1_0, e2_0, e0_1, e1_1, e2_1, e3_1, e4_1, e0_2, e1_2, e2_2, e3_2, e4_2, e0_3, e1_3, e2_3, e3_3, e4_3, s1, s2, map_zero, mul_zero, sub_zero, add_zero] at h
  linear_combination h

end OMA.P071684

theorem OMA.solution : type_of% @OMA.S_oeis_a071684.main := by
  intro T W G hT _ hW _ hG _ n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 4 := ⟨n - 4, by omega⟩
  have h := OMA.P071684.hrec T W G hT hW hG N
  have t1 : N + 4 - 1 = N + 3 := by omega
  have t2 : N + 4 - 2 = N + 2 := by omega
  have t3 : N + 4 - 3 = N + 1 := by omega
  have t4 : N + 4 - 4 = N + 0 := by omega
  simp only [t1, t2, t3, t4]
  push_cast
  linear_combination h
