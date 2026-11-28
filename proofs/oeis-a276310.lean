import OMAStatements.S_oeis_a276310
import Mathlib

namespace OMA.P276310

open PowerSeries

lemma dOfNat (m : ℕ) [m.AtLeastTwo] : derivative ℚ (ofNat(m) : PowerSeries ℚ) = 0 := by
  rw [← Nat.cast_ofNat (R := PowerSeries ℚ)]
  exact Derivation.map_natCast _ _

/-- Differentiating a relation in a module closed under K d/dx. -/
lemma modk_d (B1 B2 Q K a b c a' b' c' m10 m11 m12 m20 m21 m22 : PowerSeries ℚ)
    (ha : derivative ℚ a = a') (hb : derivative ℚ b = b') (hc : derivative ℚ c = c')
    (h1 : K * derivative ℚ B1 = m10 + m11 * B1 + m12 * B2) (h2 : K * derivative ℚ B2 = m20 + m21 * B1 + m22 * B2)
    (e : Q = a + b * B1 + c * B2) :
    K * derivative ℚ Q = (a' * K + b * m10 + c * m20) + (b' * K + b * m11 + c * m21) * B1 + (c' * K + b * m12 + c * m22) * B2 := by
  have h := congrArg (derivative ℚ) e
  simp only [map_add, Derivation.leibniz, smul_eq_mul] at h
  rw [ha, hb, hc] at h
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

lemma dl0 : derivative ℚ (-3 + 26 * X + 27 * X ^ 2 : PowerSeries ℚ) = 26 + 54 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl1 : derivative ℚ (0 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl2 : derivative ℚ (1 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl3 : derivative ℚ (-3 + 3 * X : PowerSeries ℚ) = 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl4 : derivative ℚ (11 + 9 * X : PowerSeries ℚ) = 9 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl5 : derivative ℚ (10 : PowerSeries ℚ) = 0 := by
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

lemma nz_cu : (-30 + 260 * X + 270 * X ^ 2 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_c : (X ^ 0 * (-30 + 260 * X + 270 * X ^ 2) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_cu

lemma nz_gu : (1 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_g : (X ^ 0 * (1) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_gu

lemma nz_2u : (1 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_2 : (X ^ 0 * (1) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_2u

/-- The derivative of T in the module spanned by the powers of T. -/
lemma hB1 (T G : PowerSeries ℚ) (hT : T - 2 * T ^ 2 - 2 * T ^ 3 = X) (hG : G = T) : (-3 + 26 * X + 27 * X ^ 2) * derivative ℚ T = (-3 + 3 * X) + (11 + 9 * X) * T + (10) * T ^ 2 := by
  have h := congrArg (derivative ℚ) hT
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, dOfNat, Derivation.map_natCast, Derivation.map_one_eq_zero,
    Nat.reduceSub, pow_one] at h
  have hm : (X ^ 0 * (1)) * ((-3 + 26 * X + 27 * X ^ 2) * derivative ℚ T - ((-3 + 3 * X) + (11 + 9 * X) * T + (10) * T ^ 2)) = 0 := by
    linear_combination (-3 + 11 * T + 10 * T ^ 2 + 3 * X + 9 * X * T) * h + (-23 * derivative ℚ T - 30 * T * derivative ℚ T - 27 * X * derivative ℚ T) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_w
  linear_combination this

lemma hB2 (T G : PowerSeries ℚ) (hT : T - 2 * T ^ 2 - 2 * T ^ 3 = X) (hG : G = T) : (-3 + 26 * X + 27 * X ^ 2) * derivative ℚ (T ^ 2) = (-10 * X) + (4 + 6 * X) * T + (2 + 18 * X) * T ^ 2 := by
  have hd : derivative ℚ (T ^ 2) = 2 * T ^ 1 * derivative ℚ T := by
    rw [Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.reduceSub, pow_one]
    try push_cast
    try ring
  rw [hd]
  have hm : (X ^ 0 * (1)) * ((-3 + 26 * X + 27 * X ^ 2) * (2 * T ^ 1 * derivative ℚ T) - ((-10 * X) + (4 + 6 * X) * T + (2 + 18 * X) * T ^ 2)) = 0 := by
    linear_combination (2 * T) * hB1 T G hT hG + (-10) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_2
  linear_combination this

/-- The generating function in the module spanned by the powers of T. -/
lemma e0 (T G : PowerSeries ℚ) (hT : T - 2 * T ^ 2 - 2 * T ^ 3 = X) (hG : G = T) : ((1) * G) = (0) + (1) * T + (0) * T ^ 2 := by
  have hm : (X ^ 0 * (1)) * (((1) * G) - ((0) + (1) * T + (0) * T ^ 2)) = 0 := by
    linear_combination (1) * hG + (0) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_f
  linear_combination this

lemma e1 (T G : PowerSeries ℚ) (hT : T - 2 * T ^ 2 - 2 * T ^ 3 = X) (hG : G = T) : ((-3 + 26 * X + 27 * X ^ 2) * derivative ℚ ((1) * G)) = (-3 + 3 * X) + (11 + 9 * X) * T + (10) * T ^ 2 := by
  have h := modk_d T (T ^ 2) ((1) * G) (-3 + 26 * X + 27 * X ^ 2) (0) (1) (0) (0) (0) (0) (-3 + 3 * X) (11 + 9 * X) (10) (-10 * X) (4 + 6 * X) (2 + 18 * X)
    dl1 dl2 dl1 (hB1 T G hT hG) (hB2 T G hT hG) (e0 T G hT hG)
  linear_combination h

lemma e2 (T G : PowerSeries ℚ) (hT : T - 2 * T ^ 2 - 2 * T ^ 3 = X) (hG : G = T) : ((-3 + 26 * X + 27 * X ^ 2) * derivative ℚ ((-3 + 26 * X + 27 * X ^ 2) * derivative ℚ ((1) * G))) = (-42 - 16 * X + 108 * X ^ 2) + (134 + 492 * X + 324 * X ^ 2) * T + (130 + 270 * X) * T ^ 2 := by
  have h := modk_d T (T ^ 2) ((-3 + 26 * X + 27 * X ^ 2) * derivative ℚ ((1) * G)) (-3 + 26 * X + 27 * X ^ 2) (-3 + 3 * X) (11 + 9 * X) (10) (3) (9) (0) (-3 + 3 * X) (11 + 9 * X) (10) (-10 * X) (4 + 6 * X) (2 + 18 * X)
    dl3 dl4 dl5 (hB1 T G hT hG) (hB2 T G hT hG) (e1 T G hT hG)
  linear_combination h

/-- The derived differential equation of G. -/
lemma hZ (T G : PowerSeries ℚ) (hT : T - 2 * T ^ 2 - 2 * T ^ 3 = X) (hG : G = T) : (-3) * G + (13 + 27 * X) * derivative ℚ G + (-3 + 26 * X + 27 * X ^ 2) * derivative ℚ (derivative ℚ G) = 1 := by
  have h : (90 - 780 * X - 810 * X ^ 2) * ((1) * G) + (-130 - 270 * X) * ((-3 + 26 * X + 27 * X ^ 2) * derivative ℚ ((1) * G)) + (10) * ((-3 + 26 * X + 27 * X ^ 2) * derivative ℚ ((-3 + 26 * X + 27 * X ^ 2) * derivative ℚ ((1) * G))) = -30 + 260 * X + 270 * X ^ 2 := by
    linear_combination (90 - 780 * X - 810 * X ^ 2) * e0 T G hT hG + (-130 - 270 * X) * e1 T G hT hG + (10) * e2 T G hT hG
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, dOfNat, Derivation.map_natCast, Derivation.map_one_eq_zero,
    Nat.reduceSub, pow_one] at h
  have hm : (X ^ 0 * (-30 + 260 * X + 270 * X ^ 2)) * ((-3) * G + (13 + 27 * X) * derivative ℚ G + (-3 + 26 * X + 27 * X ^ 2) * derivative ℚ (derivative ℚ G) - (1)) = 0 := by
    linear_combination h
  have := (mul_eq_zero.mp hm).resolve_left nz_c
  linear_combination this

/-- The differential equation in the form of the stated recurrence. -/
lemma hT3 (T G : PowerSeries ℚ) (hT : T - 2 * T ^ 2 - 2 * T ^ 3 = X) (hG : G = T) : (3 * X ^ 2) * G + (-13 * X ^ 2 - 27 * X ^ 3) * derivative ℚ G + (3 * X ^ 2 - 26 * X ^ 3 - 27 * X ^ 4) * derivative ℚ (derivative ℚ G) - (-X ^ 2) = 0 := by
  have h0 := hZ T G hT hG
  have hm : (X ^ 0 * (1)) * ((3 * X ^ 2) * G + (-13 * X ^ 2 - 27 * X ^ 3) * derivative ℚ G + (3 * X ^ 2 - 26 * X ^ 3 - 27 * X ^ 4) * derivative ℚ (derivative ℚ G) - (-X ^ 2)) = 0 := by
    linear_combination (-X ^ 2) * h0
  exact (mul_eq_zero.mp hm).resolve_left nz_g

lemma hTC (T G : PowerSeries ℚ) (hT : T - 2 * T ^ 2 - 2 * T ^ 3 = X) (hG : G = T) : C (3 : ℚ) * (X ^ 2 * (G)) + C (-3 : ℚ) * (X ^ 0 * (X * derivative ℚ G)) + C (13 : ℚ) * (X ^ 1 * (X * derivative ℚ G)) + C (3 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) + C (-26 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) + C (-27 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) - (C (-1 : ℚ) * X ^ 2) = 0 := by
  have h := hT3 T G hT hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h + (3 - 26 * X - 27 * X ^ 2) * theta2 G

lemma hrec (T G : PowerSeries ℚ) (hT : T - 2 * T ^ 2 - 2 * T ^ 3 = X) (hG : G = T) (N : ℕ) : ((-3) * ((N : ℚ) + 3) ^ 1 + (3) * ((N : ℚ) + 3) ^ 2) * coeff (N + 3) G + ((-39) * ((N : ℚ) + 3) ^ 0 + (65) * ((N : ℚ) + 3) ^ 1 + (-26) * ((N : ℚ) + 3) ^ 2) * coeff (N + 2) G + ((-105) * ((N : ℚ) + 3) ^ 0 + (108) * ((N : ℚ) + 3) ^ 1 + (-27) * ((N : ℚ) + 3) ^ 2) * coeff (N + 1) G = 0 := by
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
  have s2 : coeff (N + 3) (X ^ 2 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [map_add, map_sub, coeff_C_mul, e2_0, e0_1, e1_1, e0_2, e1_2, e2_2, s2, map_zero, mul_zero, sub_zero, add_zero] at h
  linear_combination h

end OMA.P276310

theorem OMA.solution : type_of% @OMA.S_oeis_a276310.main := by
  intro G _ hT n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 3 := ⟨n - 3, by omega⟩
  have h := OMA.P276310.hrec G G hT rfl N
  have t1 : N + 3 - 1 = N + 2 := by omega
  have t2 : N + 3 - 2 = N + 1 := by omega
  simp only [t1, t2]
  push_cast
  linear_combination h
