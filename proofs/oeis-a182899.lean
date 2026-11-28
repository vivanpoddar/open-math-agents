import OMAStatements.S_oeis_a182899
import Mathlib

namespace OMA.P182899

open PowerSeries

lemma dOfNat (m : ℕ) [m.AtLeastTwo] : derivative ℚ (ofNat(m) : PowerSeries ℚ) = 0 := by
  rw [← Nat.cast_ofNat (R := PowerSeries ℚ)]
  exact Derivation.map_natCast _ _

/-- The first-order differential equation satisfied by a series of the form (P + Q sqrt(Δ)) / D. -/
lemma ode (S Δ D P Q G : PowerSeries ℚ) (hS : S ^ 2 = Δ) (hG : D * G = P + Q * S) :
    2 * Δ * Q * D * derivative ℚ G
      + (2 * Δ * Q * derivative ℚ D - (2 * Δ * derivative ℚ Q + Q * derivative ℚ Δ) * D) * G
    = 2 * Δ * Q * derivative ℚ P - (2 * Δ * derivative ℚ Q + Q * derivative ℚ Δ) * P := by
  have hS' := congrArg (derivative ℚ) hS
  have hG' := congrArg (derivative ℚ) hG
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at hS' hG'
  push_cast at hS' hG'
  linear_combination (2 * Δ * Q) * hG' - (2 * Δ * derivative ℚ Q + Q * derivative ℚ Δ) * hG
    + (Q ^ 2 * S) * hS' - (2 * Q ^ 2 * derivative ℚ S) * hS

/-- Differentiating a first-order equation. -/
lemma ode_d1 (a a' b b' c c' G : PowerSeries ℚ) (ha : derivative ℚ a = a') (hb : derivative ℚ b = b')
    (hc : derivative ℚ c = c') (h : b * G + a * derivative ℚ G = c) :
    b' * G + (a' + b) * derivative ℚ G + a * derivative ℚ (derivative ℚ G) = c' := by
  have h' := congrArg (derivative ℚ) h
  simp only [map_add, Derivation.leibniz, smul_eq_mul] at h'
  rw [ha, hb, hc] at h'
  linear_combination h'

/-- Differentiating a first-order equation twice. -/
lemma ode_d2 (a a' a'' b b' b'' c c' c'' G : PowerSeries ℚ) (ha : derivative ℚ a = a') (ha' : derivative ℚ a' = a'')
    (hb : derivative ℚ b = b') (hb' : derivative ℚ b' = b'')
    (hc : derivative ℚ c = c') (hc' : derivative ℚ c' = c'') (h : b * G + a * derivative ℚ G = c) :
    b'' * G + (a'' + 2 * b') * derivative ℚ G + (2 * a' + b) * derivative ℚ (derivative ℚ G)
      + a * derivative ℚ (derivative ℚ (derivative ℚ G)) = c'' := by
  have h1 := ode_d1 a a' b b' c c' G ha hb hc h
  have h' := congrArg (derivative ℚ) h1
  simp only [map_add, Derivation.leibniz, smul_eq_mul] at h'
  rw [ha, ha', hb, hb', hc'] at h'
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

lemma dl1 : derivative ℚ (1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4 : PowerSeries ℚ) = -2 - 2 * X - 6 * X ^ 2 + 4 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl2 : derivative ℚ (1 - X - X ^ 2 : PowerSeries ℚ) = -1 - 2 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl3 : derivative ℚ (1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4 : PowerSeries ℚ) = -2 - 2 * X - 6 * X ^ 2 + 4 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl4 : derivative ℚ (-1 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma hS' (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4) (hG : G * ((1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) = 1 - X - X ^ 2 - S) : S ^ 2 = 1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4 := by
  linear_combination hS

lemma hG' (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4) (hG : G * ((1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) = 1 - X - X ^ 2 - S) : (1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4) * G = (1 - X - X ^ 2) + (-1) * S := by
  linear_combination (1) * hG + (0) * hS

lemma hODE (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4) (hG : G * ((1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) = 1 - X - X ^ 2 - S) : (2 - 2 * X - 22 * X ^ 3 - 6 * X ^ 5 + 14 * X ^ 6 - 4 * X ^ 7) * G + (-2 + 8 * X - 4 * X ^ 2 - 22 * X ^ 4 - 4 * X ^ 6 + 8 * X ^ 7 - 2 * X ^ 8) * derivative ℚ G = -12 * X ^ 2 + 4 * X ^ 3 - 4 * X ^ 4 := by
  have h := ode S (1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4) (1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4) (1 - X - X ^ 2) (-1) G (hS' S G hS hG) (hG' S G hS hG)
  simp only [dl1, dl2, dl3, dl4] at h
  linear_combination h

lemma hu : (2 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma hT (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4) (hG : G * ((1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) = 1 - X - X ^ 2 - S) : (-X + X ^ 2 + 11 * X ^ 4 + 3 * X ^ 6 - 7 * X ^ 7 + 2 * X ^ 8) * G + (X - 4 * X ^ 2 + 2 * X ^ 3 + 11 * X ^ 5 + 2 * X ^ 7 - 4 * X ^ 8 + X ^ 9) * derivative ℚ G - (6 * X ^ 3 - 2 * X ^ 4 + 2 * X ^ 5) = 0 := by
  have h0 := hODE S G hS hG
  have hc : (X ^ 0 * (2) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu
  have hm : (X ^ 0 * (2)) * ((-X + X ^ 2 + 11 * X ^ 4 + 3 * X ^ 6 - 7 * X ^ 7 + 2 * X ^ 8) * G + (X - 4 * X ^ 2 + 2 * X ^ 3 + 11 * X ^ 5 + 2 * X ^ 7 - 4 * X ^ 8 + X ^ 9) * derivative ℚ G - (6 * X ^ 3 - 2 * X ^ 4 + 2 * X ^ 5)) = 0 := by
    linear_combination (-X) * h0
  exact (mul_eq_zero.mp hm).resolve_left hc

lemma hTC (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4) (hG : G * ((1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) = 1 - X - X ^ 2 - S) : C (-1 : ℚ) * (X ^ 1 * (G)) + C (1 : ℚ) * (X ^ 2 * (G)) + C (11 : ℚ) * (X ^ 4 * (G)) + C (3 : ℚ) * (X ^ 6 * (G)) + C (-7 : ℚ) * (X ^ 7 * (G)) + C (2 : ℚ) * (X ^ 8 * (G)) + C (1 : ℚ) * (X ^ 0 * (X * derivative ℚ G)) + C (-4 : ℚ) * (X ^ 1 * (X * derivative ℚ G)) + C (2 : ℚ) * (X ^ 2 * (X * derivative ℚ G)) + C (11 : ℚ) * (X ^ 4 * (X * derivative ℚ G)) + C (2 : ℚ) * (X ^ 6 * (X * derivative ℚ G)) + C (-4 : ℚ) * (X ^ 7 * (X * derivative ℚ G)) + C (1 : ℚ) * (X ^ 8 * (X * derivative ℚ G)) - (C (6 : ℚ) * X ^ 3 + C (-2 : ℚ) * X ^ 4 + C (2 : ℚ) * X ^ 5) = 0 := by
  have h := hT S G hS hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h

lemma hrec (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4) (hG : G * ((1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) = 1 - X - X ^ 2 - S) (N : ℕ) : ((1) * ((N : ℚ) + 8) ^ 1) * coeff (N + 8) G + ((3) * ((N : ℚ) + 8) ^ 0 + (-4) * ((N : ℚ) + 8) ^ 1) * coeff (N + 7) G + ((-3) * ((N : ℚ) + 8) ^ 0 + (2) * ((N : ℚ) + 8) ^ 1) * coeff (N + 6) G + ((-33) * ((N : ℚ) + 8) ^ 0 + (11) * ((N : ℚ) + 8) ^ 1) * coeff (N + 4) G + ((-9) * ((N : ℚ) + 8) ^ 0 + (2) * ((N : ℚ) + 8) ^ 1) * coeff (N + 2) G + ((21) * ((N : ℚ) + 8) ^ 0 + (-4) * ((N : ℚ) + 8) ^ 1) * coeff (N + 1) G + ((-6) * ((N : ℚ) + 8) ^ 0 + (1) * ((N : ℚ) + 8) ^ 1) * coeff (N + 0) G = 0 := by
  have h := congrArg (coeff (N + 8)) (hTC S G hS hG)
  have e1_0 : coeff (N + 8) (X ^ 1 * (G)) = ((N : ℚ) + 7) ^ 0 * coeff (N + 7) G := by
    rw [show N + 8 = N + 7 + 1 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e2_0 : coeff (N + 8) (X ^ 2 * (G)) = ((N : ℚ) + 6) ^ 0 * coeff (N + 6) G := by
    rw [show N + 8 = N + 6 + 2 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e4_0 : coeff (N + 8) (X ^ 4 * (G)) = ((N : ℚ) + 4) ^ 0 * coeff (N + 4) G := by
    rw [show N + 8 = N + 4 + 4 from rfl, coeff_X_pow_mul]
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
  have e4_1 : coeff (N + 8) (X ^ 4 * (X * derivative ℚ G)) = ((N : ℚ) + 4) ^ 1 * coeff (N + 4) G := by
    rw [show N + 8 = N + 4 + 4 from rfl, coeff_X_pow_mul, coeff_theta]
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
  have s3 : coeff (N + 8) (X ^ 3 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s4 : coeff (N + 8) (X ^ 4 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s5 : coeff (N + 8) (X ^ 5 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [map_add, map_sub, coeff_C_mul, e1_0, e2_0, e4_0, e6_0, e7_0, e8_0, e0_1, e1_1, e2_1, e4_1, e6_1, e7_1, e8_1, s3, s4, s5, map_zero, mul_zero, sub_zero, add_zero] at h
  linear_combination h

end OMA.P182899

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a182899.main := by
  intro T G hT hG0 n hn
  have hS : (1 - X - X ^ 2 - 2 * X ^ 3 * T) ^ 2 = 1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4 := by
    linear_combination (-4 * X ^ 3) * hT
  have hG : G * ((1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) = 1 - X - X ^ 2 - (1 - X - X ^ 2 - 2 * X ^ 3 * T) := by
    linear_combination hG0
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 8 := ⟨n - 8, by omega⟩
  have h := OMA.P182899.hrec (1 - X - X ^ 2 - 2 * X ^ 3 * T) G hS hG N
  have t1 : N + 8 - 1 = N + 7 := by omega
  have t2 : N + 8 - 2 = N + 6 := by omega
  have t4 : N + 8 - 4 = N + 4 := by omega
  have t6 : N + 8 - 6 = N + 2 := by omega
  have t7 : N + 8 - 7 = N + 1 := by omega
  have t8 : N + 8 - 8 = N + 0 := by omega
  simp only [t1, t2, t4, t6, t7, t8]
  push_cast
  linear_combination h
