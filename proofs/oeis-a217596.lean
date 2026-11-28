import OMAStatements.S_oeis_a217596
import Mathlib

namespace OMA.P217596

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

lemma dl0 : derivative ℚ (-5 + 22 * X + 27 * X ^ 2 : PowerSeries ℚ) = 22 + 54 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl1 : derivative ℚ (1 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl2 : derivative ℚ (-1 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl3 : derivative ℚ (5 + 13 * X : PowerSeries ℚ) = 13 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl4 : derivative ℚ (-15 - 15 * X : PowerSeries ℚ) = -15 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl5 : derivative ℚ (-10 - 18 * X : PowerSeries ℚ) = -18 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl6 : derivative ℚ (0 : PowerSeries ℚ) = 0 := by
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

lemma nz_f : (X ^ 1 * (1) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_fu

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

lemma nz_cu : (-5 + 22 * X + 27 * X ^ 2 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_c : (X ^ 0 * (-5 + 22 * X + 27 * X ^ 2) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_cu

lemma nz_gu : (1 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_g : (X ^ 0 * (1) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_gu

/-- The derivative of T in the module spanned by 1, T, T^2. -/
lemma hB1 (T G : PowerSeries ℚ) (hT : T - T ^ 2 - T ^ 3 = X) (hG : G * T = X) : (-5 + 22 * X + 27 * X ^ 2) * derivative ℚ T = (-5 + 3 * X) + (9 + 9 * X) * T + (8) * T ^ 2 := by
  have h := congrArg (derivative ℚ) hT
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one] at h
  have hm : (X ^ 0 * (1)) * ((-5 + 22 * X + 27 * X ^ 2) * derivative ℚ T - ((-5 + 3 * X) + (9 + 9 * X) * T + (8) * T ^ 2)) = 0 := by
    linear_combination (-5 + 9 * T + 8 * T ^ 2 + 3 * X + 9 * X * T) * h + (-19 * derivative ℚ T - 24 * T * derivative ℚ T - 27 * X * derivative ℚ T) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_w
  linear_combination this

lemma hB2 (T G : PowerSeries ℚ) (hT : T - T ^ 2 - T ^ 3 = X) (hG : G * T = X) : (-5 + 22 * X + 27 * X ^ 2) * derivative ℚ (T ^ 2) = (-16 * X) + (6 + 6 * X) * T + (2 + 18 * X) * T ^ 2 := by
  have hd : derivative ℚ (T ^ 2) = 2 * T * derivative ℚ T := by
    rw [pow_two, Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  rw [hd]
  have hm : (X ^ 0 * (1)) * ((-5 + 22 * X + 27 * X ^ 2) * (2 * T * derivative ℚ T) - ((-16 * X) + (6 + 6 * X) * T + (2 + 18 * X) * T ^ 2)) = 0 := by
    linear_combination (2 * T) * hB1 T G hT hG + (-16) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_2
  linear_combination this

/-- The generating function in the module spanned by 1, T, T^2. -/
lemma e0 (T G : PowerSeries ℚ) (hT : T - T ^ 2 - T ^ 3 = X) (hG : G * T = X) : ((1) * G) = (1) + (-1) * T + (-1) * T ^ 2 := by
  have hm : (X ^ 1 * (1)) * (((1) * G) - ((1) + (-1) * T + (-1) * T ^ 2)) = 0 := by
    linear_combination (1 - T - T ^ 2) * hG + (-G) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_f
  linear_combination this

lemma e1 (T G : PowerSeries ℚ) (hT : T - T ^ 2 - T ^ 3 = X) (hG : G * T = X) : (-5 + 22 * X + 27 * X ^ 2) * derivative ℚ ((1) * G) = (5 + 13 * X) + (-15 - 15 * X) * T + (-10 - 18 * X) * T ^ 2 := by
  have h := mod3_d0 T (T ^ 2) ((1) * G) (1) (-1) (-1) (0) (0) (0)
    dl1 dl2 dl2 (e0 T G hT hG)
  linear_combination (-5 + 22 * X + 27 * X ^ 2) * h + (-1) * hB1 T G hT hG + (-1) * hB2 T G hT hG

lemma e2 (T G : PowerSeries ℚ) (hT : T - T ^ 2 - T ^ 3 = X) (hG : G * T = X) : (-5 + 22 * X + 27 * X ^ 2) * ((22 + 54 * X) * derivative ℚ ((1) * G) + (-5 + 22 * X + 27 * X ^ 2) * derivative ℚ (derivative ℚ ((1) * G)))
    = (10 + 476 * X + 594 * X ^ 2) + (-120 - 768 * X - 648 * X ^ 2) * T + (-50 - 732 * X - 810 * X ^ 2) * T ^ 2 := by
  have h := mod3_d T (T ^ 2) ((1) * G) (-5 + 22 * X + 27 * X ^ 2) (22 + 54 * X) (-5 + 3 * X) (9 + 9 * X) (8) (-16 * X) (6 + 6 * X) (2 + 18 * X)
    (5 + 13 * X) (-15 - 15 * X) (-10 - 18 * X) (13) (-15) (-18) dl0 dl3 dl4 dl5
    (hB1 T G hT hG) (hB2 T G hT hG) (e1 T G hT hG)
  linear_combination h

/-- The second-order equation of H. -/
lemma ode2 (T G : PowerSeries ℚ) (hT : T - T ^ 2 - T ^ 3 = X) (hG : G * T = X) : (25 - 125 * X - 69 * X ^ 2 + 81 * X ^ 3) * derivative ℚ (derivative ℚ ((1) * G)) + (-40 - 168 * X) * derivative ℚ ((1) * G)
    + (90 + 18 * X) * ((1) * G) = 30 + 6 * X := by
  have hm : (X ^ 0 * (-5 + 22 * X + 27 * X ^ 2)) * ((25 - 125 * X - 69 * X ^ 2 + 81 * X ^ 3) * derivative ℚ (derivative ℚ ((1) * G)) + (-40 - 168 * X) * derivative ℚ ((1) * G)
      + (90 + 18 * X) * ((1) * G) - (30 + 6 * X)) = 0 := by
    linear_combination (-450 + 1890 * X + 2826 * X ^ 2 + 486 * X ^ 3) * e0 T G hT hG + (70 + 36 * X - 162 * X ^ 2) * e1 T G hT hG + (-5 + 3 * X) * e2 T G hT hG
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
lemma hZ (T G : PowerSeries ℚ) (hT : T - T ^ 2 - T ^ 3 = X) (hG : G * T = X) : (90 + 18 * X) * G + (-40 - 168 * X) * derivative ℚ G + (25 - 125 * X - 69 * X ^ 2 + 81 * X ^ 3) * derivative ℚ (derivative ℚ G) = 30 + 6 * X := by
  have h := ode2 T G hT hG
  rw [ddH_eq, dH_eq] at h
  linear_combination h

/-- The differential equation in the form of the stated recurrence. -/
lemma hT3 (T G : PowerSeries ℚ) (hT : T - T ^ 2 - T ^ 3 = X) (hG : G * T = X) : (90 * X ^ 2 + 18 * X ^ 3) * G + (-40 * X ^ 2 - 168 * X ^ 3) * derivative ℚ G + (25 * X ^ 2 - 125 * X ^ 3 - 69 * X ^ 4 + 81 * X ^ 5) * derivative ℚ (derivative ℚ G) - (30 * X ^ 2 + 6 * X ^ 3) = 0 := by
  have h0 := hZ T G hT hG
  have hm : (X ^ 0 * (1)) * ((90 * X ^ 2 + 18 * X ^ 3) * G + (-40 * X ^ 2 - 168 * X ^ 3) * derivative ℚ G + (25 * X ^ 2 - 125 * X ^ 3 - 69 * X ^ 4 + 81 * X ^ 5) * derivative ℚ (derivative ℚ G) - (30 * X ^ 2 + 6 * X ^ 3)) = 0 := by
    linear_combination (X ^ 2) * h0
  exact (mul_eq_zero.mp hm).resolve_left nz_g

lemma hTC (T G : PowerSeries ℚ) (hT : T - T ^ 2 - T ^ 3 = X) (hG : G * T = X) : C (90 : ℚ) * (X ^ 2 * (G)) + C (18 : ℚ) * (X ^ 3 * (G)) + C (-25 : ℚ) * (X ^ 0 * (X * derivative ℚ G)) + C (85 : ℚ) * (X ^ 1 * (X * derivative ℚ G)) + C (-99 : ℚ) * (X ^ 2 * (X * derivative ℚ G)) + C (-81 : ℚ) * (X ^ 3 * (X * derivative ℚ G)) + C (25 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) + C (-125 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) + C (-69 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) + C (81 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ G))) - (C (30 : ℚ) * X ^ 2 + C (6 : ℚ) * X ^ 3) = 0 := by
  have h := hT3 T G hT hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h + (25 - 125 * X - 69 * X ^ 2 + 81 * X ^ 3) * theta2 G

lemma hrec (T G : PowerSeries ℚ) (hT : T - T ^ 2 - T ^ 3 = X) (hG : G * T = X) (N : ℕ) : ((-25) * ((N : ℚ) + 4) ^ 1 + (25) * ((N : ℚ) + 4) ^ 2) * coeff (N + 4) G + ((-210) * ((N : ℚ) + 4) ^ 0 + (335) * ((N : ℚ) + 4) ^ 1 + (-125) * ((N : ℚ) + 4) ^ 2) * coeff (N + 3) G + ((12) * ((N : ℚ) + 4) ^ 0 + (177) * ((N : ℚ) + 4) ^ 1 + (-69) * ((N : ℚ) + 4) ^ 2) * coeff (N + 2) G + ((990) * ((N : ℚ) + 4) ^ 0 + (-567) * ((N : ℚ) + 4) ^ 1 + (81) * ((N : ℚ) + 4) ^ 2) * coeff (N + 1) G = 0 := by
  have h := congrArg (coeff (N + 4)) (hTC T G hT hG)
  have e2_0 : coeff (N + 4) (X ^ 2 * (G)) = ((N : ℚ) + 2) ^ 0 * coeff (N + 2) G := by
    rw [show N + 4 = N + 2 + 2 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e3_0 : coeff (N + 4) (X ^ 3 * (G)) = ((N : ℚ) + 1) ^ 0 * coeff (N + 1) G := by
    rw [show N + 4 = N + 1 + 3 from rfl, coeff_X_pow_mul]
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
  have s2 : coeff (N + 4) (X ^ 2 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s3 : coeff (N + 4) (X ^ 3 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [map_add, map_sub, coeff_C_mul, e2_0, e3_0, e0_1, e1_1, e2_1, e3_1, e0_2, e1_2, e2_2, e3_2, s2, s3, map_zero, mul_zero, sub_zero, add_zero] at h
  linear_combination h

end OMA.P217596

theorem OMA.solution : type_of% @OMA.S_oeis_a217596.main := by
  intro T G _ hT hG n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 4 := ⟨n - 4, by omega⟩
  have h := OMA.P217596.hrec T G hT hG N
  have t1 : N + 4 - 1 = N + 3 := by omega
  have t2 : N + 4 - 2 = N + 2 := by omega
  have t3 : N + 4 - 3 = N + 1 := by omega
  simp only [t1, t2, t3]
  push_cast
  linear_combination h
