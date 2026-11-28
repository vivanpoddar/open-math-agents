import OMAStatements.S_oeis_a097188
import Mathlib

namespace OMA.P097188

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

lemma dl0 : derivative ℚ (-1 + 9 * X : PowerSeries ℚ) = 9 := by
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

lemma dl3 : derivative ℚ (0 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one]
  try push_cast
  try ring

lemma dl4 : derivative ℚ (-3 : PowerSeries ℚ) = 0 := by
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

lemma nz_wu : (3 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_w : (X ^ 0 * (3) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_wu

lemma nz_cu : (3 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma nz_c : (X ^ 0 * (3) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) nz_cu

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
lemma hB1 (T G : PowerSeries ℚ) (hT : T ^ 3 = 1 - 9 * X) (hG : 3 * X * G = 1 - T) : (-1 + 9 * X) * derivative ℚ T = (0) + (3) * T + (0) * T ^ 2 := by
  have h := congrArg (derivative ℚ) hT
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, dOfNat, Derivation.map_natCast, Derivation.map_one_eq_zero,
    Nat.reduceSub, pow_one] at h
  have hm : (X ^ 0 * (3)) * ((-1 + 9 * X) * derivative ℚ T - ((0) + (3) * T + (0) * T ^ 2)) = 0 := by
    linear_combination (-T) * h + (3 * derivative ℚ T) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_w
  linear_combination this

lemma hB2 (T G : PowerSeries ℚ) (hT : T ^ 3 = 1 - 9 * X) (hG : 3 * X * G = 1 - T) : (-1 + 9 * X) * derivative ℚ (T ^ 2) = (0) + (0) * T + (6) * T ^ 2 := by
  have hd : derivative ℚ (T ^ 2) = 2 * T ^ 1 * derivative ℚ T := by
    rw [Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.reduceSub, pow_one]
    try push_cast
    try ring
  rw [hd]
  have hm : (X ^ 0 * (1)) * ((-1 + 9 * X) * (2 * T ^ 1 * derivative ℚ T) - ((0) + (0) * T + (6) * T ^ 2)) = 0 := by
    linear_combination (2 * T) * hB1 T G hT hG + (0) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_2
  linear_combination this

/-- The generating function in the module spanned by the powers of T. -/
lemma e0 (T G : PowerSeries ℚ) (hT : T ^ 3 = 1 - 9 * X) (hG : 3 * X * G = 1 - T) : ((3 * X) * G) = (1) + (-1) * T + (0) * T ^ 2 := by
  have hm : (X ^ 0 * (1)) * (((3 * X) * G) - ((1) + (-1) * T + (0) * T ^ 2)) = 0 := by
    linear_combination (1) * hG + (0) * hT
  have := (mul_eq_zero.mp hm).resolve_left nz_f
  linear_combination this

lemma e1 (T G : PowerSeries ℚ) (hT : T ^ 3 = 1 - 9 * X) (hG : 3 * X * G = 1 - T) : ((-1 + 9 * X) * derivative ℚ ((3 * X) * G)) = (0) + (-3) * T + (0) * T ^ 2 := by
  have h := modk_d T (T ^ 2) ((3 * X) * G) (-1 + 9 * X) (1) (-1) (0) (0) (0) (0) (0) (3) (0) (0) (0) (6)
    dl1 dl2 dl3 (hB1 T G hT hG) (hB2 T G hT hG) (e0 T G hT hG)
  linear_combination h

lemma e2 (T G : PowerSeries ℚ) (hT : T ^ 3 = 1 - 9 * X) (hG : 3 * X * G = 1 - T) : ((-1 + 9 * X) * derivative ℚ ((-1 + 9 * X) * derivative ℚ ((3 * X) * G))) = (0) + (-9) * T + (0) * T ^ 2 := by
  have h := modk_d T (T ^ 2) ((-1 + 9 * X) * derivative ℚ ((3 * X) * G)) (-1 + 9 * X) (0) (-3) (0) (0) (0) (0) (0) (3) (0) (0) (0) (6)
    dl3 dl4 dl3 (hB1 T G hT hG) (hB2 T G hT hG) (e1 T G hT hG)
  linear_combination h

/-- The derived differential equation of G. -/
lemma hZ (T G : PowerSeries ℚ) (hT : T ^ 3 = 1 - 9 * X) (hG : 3 * X * G = 1 - T) : (-1 + 6 * X) * G + (-X + 9 * X ^ 2) * derivative ℚ G = -1 := by
  have h : (-3) * ((3 * X) * G) + (1) * ((-1 + 9 * X) * derivative ℚ ((3 * X) * G)) + (0) * ((-1 + 9 * X) * derivative ℚ ((-1 + 9 * X) * derivative ℚ ((3 * X) * G))) = -3 := by
    linear_combination (-3) * e0 T G hT hG + (1) * e1 T G hT hG + (0) * e2 T G hT hG
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, dOfNat, Derivation.map_natCast, Derivation.map_one_eq_zero,
    Nat.reduceSub, pow_one] at h
  have hm : (X ^ 0 * (3)) * ((-1 + 6 * X) * G + (-X + 9 * X ^ 2) * derivative ℚ G - (-1)) = 0 := by
    linear_combination h
  have := (mul_eq_zero.mp hm).resolve_left nz_c
  linear_combination this

/-- The differential equation in the form of the stated recurrence. -/
lemma hT3 (T G : PowerSeries ℚ) (hT : T ^ 3 = 1 - 9 * X) (hG : 3 * X * G = 1 - T) : (1 - 6 * X) * G + (X - 9 * X ^ 2) * derivative ℚ G - (1) = 0 := by
  have h0 := hZ T G hT hG
  have hm : (X ^ 0 * (1)) * ((1 - 6 * X) * G + (X - 9 * X ^ 2) * derivative ℚ G - (1)) = 0 := by
    linear_combination (-1) * h0
  exact (mul_eq_zero.mp hm).resolve_left nz_g

lemma hTC (T G : PowerSeries ℚ) (hT : T ^ 3 = 1 - 9 * X) (hG : 3 * X * G = 1 - T) : C (1 : ℚ) * (X ^ 0 * (G)) + C (-6 : ℚ) * (X ^ 1 * (G)) + C (1 : ℚ) * (X ^ 0 * (X * derivative ℚ G)) + C (-9 : ℚ) * (X ^ 1 * (X * derivative ℚ G)) - (C (1 : ℚ) * X ^ 0) = 0 := by
  have h := hT3 T G hT hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h

lemma hrec (T G : PowerSeries ℚ) (hT : T ^ 3 = 1 - 9 * X) (hG : 3 * X * G = 1 - T) (N : ℕ) : ((1) * ((N : ℚ) + 1) ^ 0 + (1) * ((N : ℚ) + 1) ^ 1) * coeff (N + 1) G + ((3) * ((N : ℚ) + 1) ^ 0 + (-9) * ((N : ℚ) + 1) ^ 1) * coeff (N + 0) G = 0 := by
  have h := congrArg (coeff (N + 1)) (hTC T G hT hG)
  have e0_0 : coeff (N + 1) (X ^ 0 * (G)) = ((N : ℚ) + 1) ^ 0 * coeff (N + 1) G := by
    rw [show N + 1 = N + 1 + 0 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e1_0 : coeff (N + 1) (X ^ 1 * (G)) = ((N : ℚ) + 0) ^ 0 * coeff (N + 0) G := by
    rw [show N + 1 = N + 0 + 1 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e0_1 : coeff (N + 1) (X ^ 0 * (X * derivative ℚ G)) = ((N : ℚ) + 1) ^ 1 * coeff (N + 1) G := by
    rw [show N + 1 = N + 1 + 0 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e1_1 : coeff (N + 1) (X ^ 1 * (X * derivative ℚ G)) = ((N : ℚ) + 0) ^ 1 * coeff (N + 0) G := by
    rw [show N + 1 = N + 0 + 1 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have s0 : coeff (N + 1) (X ^ 0 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [map_add, map_sub, coeff_C_mul, e0_0, e1_0, e0_1, e1_1, s0, map_zero, mul_zero, sub_zero, add_zero] at h
  linear_combination h

end OMA.P097188

theorem OMA.solution : type_of% @OMA.S_oeis_a097188.main := by
  intro T G hT _ hG n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have h := OMA.P097188.hrec T G hT hG N
  have t1 : N + 1 - 1 = N + 0 := by omega
  simp only [t1]
  push_cast
  linear_combination h
