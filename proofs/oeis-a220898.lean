import OMAStatements.S_oeis_a220898
import Mathlib

namespace OMA.P220898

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

lemma dl0 : derivative ℚ (-4 * X + 19 * X ^ 2 + 23 * X ^ 3 : PowerSeries ℚ) = -4 + 38 * X + 69 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl1 : derivative ℚ (0 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl2 : derivative ℚ (3 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl3 : derivative ℚ (-1 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl4 : derivative ℚ (4 - 23 * X : PowerSeries ℚ) = -23 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl5 : derivative ℚ (-4 + 23 * X : PowerSeries ℚ) = 23 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl6 : derivative ℚ (1 : PowerSeries ℚ) = 0 := by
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

lemma nz_cu : (32 - 368 * X + 1058 * X ^ 2 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_c : (X ^ 0 * (32 - 368 * X + 1058 * X ^ 2) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_cu

lemma nz_gu : (1 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_g : (X ^ 0 * (1) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_gu

/-- The derivative of T in the module spanned by 1, T, T^2. -/
lemma hB1 (T G : PowerSeries ℚ) (hT : (1 + X) * T = (1 + X) + X * T ^ 3) (hG : G = T * (3 - T)) : (-4 * X + 19 * X ^ 2 + 23 * X ^ 3) * derivative ℚ T = (-2 - 2 * X) + (2 - 7 * X) * T + (3 * X) * T ^ 2 := by
  have h := congrArg (derivative ℚ) hT
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one] at h
  have hm : (X ^ 0 * (1)) * ((-4 * X + 19 * X ^ 2 + 23 * X ^ 3) * derivative ℚ T - ((-2 - 2 * X) + (2 - 7 * X) * T + (3 * X) * T ^ 2)) = 0 := by
    linear_combination (-4 * X - 4 * X ^ 2 + 9 * X ^ 2 * T + 6 * X ^ 2 * T ^ 2) * h + (-2 + 4 * X - 9 * X * T - 6 * X * T ^ 2 - 27 * X ^ 2 * derivative ℚ T - 18 * X ^ 2 * T * derivative ℚ T) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_w
  linear_combination this

lemma hB2 (T G : PowerSeries ℚ) (hT : (1 + X) * T = (1 + X) + X * T ^ 3) (hG : G = T * (3 - T)) : (-4 * X + 19 * X ^ 2 + 23 * X ^ 3) * derivative ℚ (T ^ 2) = (-6 - 6 * X) + (2 + 2 * X) * T + (4 - 14 * X) * T ^ 2 := by
  have hd : derivative ℚ (T ^ 2) = 2 * T * derivative ℚ T := by
    rw [pow_two, Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  rw [hd]
  have hm : (X ^ 0 * (1)) * ((-4 * X + 19 * X ^ 2 + 23 * X ^ 3) * (2 * T * derivative ℚ T) - ((-6 - 6 * X) + (2 + 2 * X) * T + (4 - 14 * X) * T ^ 2)) = 0 := by
    linear_combination (2 * T) * hB1 T G hT hG + (-6) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_2
  linear_combination this

/-- The generating function in the module spanned by 1, T, T^2. -/
lemma e0 (T G : PowerSeries ℚ) (hT : (1 + X) * T = (1 + X) + X * T ^ 3) (hG : G = T * (3 - T)) : ((1) * G) = (0) + (3) * T + (-1) * T ^ 2 := by
  have hm : (X ^ 0 * (1)) * (((1) * G) - ((0) + (3) * T + (-1) * T ^ 2)) = 0 := by
    linear_combination (1) * hG + (0) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_f
  linear_combination this

lemma e1 (T G : PowerSeries ℚ) (hT : (1 + X) * T = (1 + X) + X * T ^ 3) (hG : G = T * (3 - T)) : (-4 * X + 19 * X ^ 2 + 23 * X ^ 3) * derivative ℚ ((1) * G) = (0) + (4 - 23 * X) * T + (-4 + 23 * X) * T ^ 2 := by
  have h := mod3_d0 T (T ^ 2) ((1) * G) (0) (3) (-1) (0) (0) (0)
    dl1 dl2 dl3 (e0 T G hT hG)
  linear_combination (-4 * X + 19 * X ^ 2 + 23 * X ^ 3) * h + (3) * hB1 T G hT hG + (-1) * hB2 T G hT hG

lemma e2 (T G : PowerSeries ℚ) (hT : (1 + X) * T = (1 + X) + X * T ^ 3) (hG : G = T * (3 - T)) : (-4 * X + 19 * X ^ 2 + 23 * X ^ 3) * ((-4 + 38 * X + 69 * X ^ 2) * derivative ℚ ((1) * G) + (-4 * X + 19 * X ^ 2 + 23 * X ^ 3) * derivative ℚ (derivative ℚ ((1) * G)))
    = (16 - 76 * X - 92 * X ^ 2) + (56 * X - 230 * X ^ 2 - 529 * X ^ 3) * T + (-16 + 68 * X + 46 * X ^ 2 + 529 * X ^ 3) * T ^ 2 := by
  have h := mod3_d T (T ^ 2) ((1) * G) (-4 * X + 19 * X ^ 2 + 23 * X ^ 3) (-4 + 38 * X + 69 * X ^ 2) (-2 - 2 * X) (2 - 7 * X) (3 * X) (-6 - 6 * X) (2 + 2 * X) (4 - 14 * X)
    (0) (4 - 23 * X) (-4 + 23 * X) (0) (-23) (23) dl0 dl1 dl4 dl5
    (hB1 T G hT hG) (hB2 T G hT hG) (e1 T G hT hG)
  linear_combination h

/-- The second-order equation of H. -/
lemma ode2 (T G : PowerSeries ℚ) (hT : (1 + X) * T = (1 + X) + X * T ^ 3) (hG : G = T * (3 - T)) : (-4 * X ^ 2 + 15 * X ^ 3 + 42 * X ^ 4 + 23 * X ^ 5) * derivative ℚ (derivative ℚ ((1) * G)) + (-10 * X + 26 * X ^ 2 + 82 * X ^ 3 + 46 * X ^ 4) * derivative ℚ ((1) * G)
    + (-2 + 4 * X) * ((1) * G) = -4 - 4 * X := by
  have hm : (X ^ 0 * (32 - 368 * X + 1058 * X ^ 2)) * ((-4 * X ^ 2 + 15 * X ^ 3 + 42 * X ^ 4 + 23 * X ^ 5) * derivative ℚ (derivative ℚ ((1) * G)) + (-10 * X + 26 * X ^ 2 + 82 * X ^ 3 + 46 * X ^ 4) * derivative ℚ ((1) * G)
      + (-2 + 4 * X) * ((1) * G) - (-4 - 4 * X)) = 0 := by
    linear_combination (-64 + 864 * X - 3588 * X ^ 2 + 4232 * X ^ 3) * e0 T G hT hG + (48 - 260 * X + 92 * X ^ 2 - 1058 * X ^ 3) * e1 T G hT hG + (-8 + 46 * X) * e2 T G hT hG
  have := (mul_eq_zero.mp hm).resolve_left nz_c
  linear_combination this

lemma dH_eq (G : PowerSeries ℚ) : derivative ℚ ((1) * G)
    = (0) * G + (1) * derivative ℚ G := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma ddH_eq (G : PowerSeries ℚ) : derivative ℚ (derivative ℚ ((1) * G))
    = (0) * G + (0) * derivative ℚ G + (1) * derivative ℚ (derivative ℚ G) := by
  rw [dH_eq]
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

/-- The derived differential equation of G. -/
lemma hZ (T G : PowerSeries ℚ) (hT : (1 + X) * T = (1 + X) + X * T ^ 3) (hG : G = T * (3 - T)) : (-2 + 4 * X) * G + (-10 * X + 26 * X ^ 2 + 82 * X ^ 3 + 46 * X ^ 4) * derivative ℚ G + (-4 * X ^ 2 + 15 * X ^ 3 + 42 * X ^ 4 + 23 * X ^ 5) * derivative ℚ (derivative ℚ G) = -4 - 4 * X := by
  have h := ode2 T G hT hG
  rw [ddH_eq, dH_eq] at h
  linear_combination h

/-- The differential equation in the form of the stated recurrence. -/
lemma hT3 (T G : PowerSeries ℚ) (hT : (1 + X) * T = (1 + X) + X * T ^ 3) (hG : G = T * (3 - T)) : (2 - 4 * X) * G + (10 * X - 26 * X ^ 2 - 82 * X ^ 3 - 46 * X ^ 4) * derivative ℚ G + (4 * X ^ 2 - 15 * X ^ 3 - 42 * X ^ 4 - 23 * X ^ 5) * derivative ℚ (derivative ℚ G) - (4 + 4 * X) = 0 := by
  have h0 := hZ T G hT hG
  have hm : (X ^ 0 * (1)) * ((2 - 4 * X) * G + (10 * X - 26 * X ^ 2 - 82 * X ^ 3 - 46 * X ^ 4) * derivative ℚ G + (4 * X ^ 2 - 15 * X ^ 3 - 42 * X ^ 4 - 23 * X ^ 5) * derivative ℚ (derivative ℚ G) - (4 + 4 * X)) = 0 := by
    linear_combination (-1) * h0
  exact (mul_eq_zero.mp hm).resolve_left nz_g

lemma hTC (T G : PowerSeries ℚ) (hT : (1 + X) * T = (1 + X) + X * T ^ 3) (hG : G = T * (3 - T)) : C (2 : ℚ) * (X ^ 0 * (G)) + C (-4 : ℚ) * (X ^ 1 * (G)) + C (6 : ℚ) * (X ^ 0 * (X * derivative ℚ G)) + C (-11 : ℚ) * (X ^ 1 * (X * derivative ℚ G)) + C (-40 : ℚ) * (X ^ 2 * (X * derivative ℚ G)) + C (-23 : ℚ) * (X ^ 3 * (X * derivative ℚ G)) + C (4 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) + C (-15 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) + C (-42 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) + C (-23 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ G))) - (C (4 : ℚ) * X ^ 0 + C (4 : ℚ) * X ^ 1) = 0 := by
  have h := hT3 T G hT hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h + (4 - 15 * X - 42 * X ^ 2 - 23 * X ^ 3) * theta2 G

lemma hrec (T G : PowerSeries ℚ) (hT : (1 + X) * T = (1 + X) + X * T ^ 3) (hG : G = T * (3 - T)) (N : ℕ) : ((2) * ((N : ℚ) + 3) ^ 0 + (6) * ((N : ℚ) + 3) ^ 1 + (4) * ((N : ℚ) + 3) ^ 2) * coeff (N + 3) G + ((-8) * ((N : ℚ) + 3) ^ 0 + (19) * ((N : ℚ) + 3) ^ 1 + (-15) * ((N : ℚ) + 3) ^ 2) * coeff (N + 2) G + ((-88) * ((N : ℚ) + 3) ^ 0 + (128) * ((N : ℚ) + 3) ^ 1 + (-42) * ((N : ℚ) + 3) ^ 2) * coeff (N + 1) G + ((-138) * ((N : ℚ) + 3) ^ 0 + (115) * ((N : ℚ) + 3) ^ 1 + (-23) * ((N : ℚ) + 3) ^ 2) * coeff (N + 0) G = 0 := by
  have h := congrArg (coeff (N + 3)) (hTC T G hT hG)
  have e0_0 : coeff (N + 3) (X ^ 0 * (G)) = ((N : ℚ) + 3) ^ 0 * coeff (N + 3) G := by
    rw [show N + 3 = N + 3 + 0 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e1_0 : coeff (N + 3) (X ^ 1 * (G)) = ((N : ℚ) + 2) ^ 0 * coeff (N + 2) G := by
    rw [show N + 3 = N + 2 + 1 from rfl, coeff_X_pow_mul]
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
  have e3_1 : coeff (N + 3) (X ^ 3 * (X * derivative ℚ G)) = ((N : ℚ) + 0) ^ 1 * coeff (N + 0) G := by
    rw [show N + 3 = N + 0 + 3 from rfl, coeff_X_pow_mul, coeff_theta]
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
  have e3_2 : coeff (N + 3) (X ^ 3 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 0) ^ 2 * coeff (N + 0) G := by
    rw [show N + 3 = N + 0 + 3 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have s0 : coeff (N + 3) (X ^ 0 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s1 : coeff (N + 3) (X ^ 1 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [map_add, map_sub, coeff_C_mul, e0_0, e1_0, e0_1, e1_1, e2_1, e3_1, e0_2, e1_2, e2_2, e3_2, s0, s1, map_zero, mul_zero, sub_zero, add_zero] at h
  linear_combination h

end OMA.P220898

theorem OMA.solution : type_of% @OMA.S_oeis_a220898.main := by
  intro T G hT hG _ n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 3 := ⟨n - 3, by omega⟩
  have h := OMA.P220898.hrec T G hT hG N
  have t1 : N + 3 - 1 = N + 2 := by omega
  have t2 : N + 3 - 2 = N + 1 := by omega
  have t3 : N + 3 - 3 = N + 0 := by omega
  simp only [t1, t2, t3]
  push_cast
  linear_combination h
