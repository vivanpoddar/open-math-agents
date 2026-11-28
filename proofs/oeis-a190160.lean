import OMAStatements.S_oeis_a190160
import Mathlib

namespace OMA.P190160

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

lemma dl1 : derivative ℚ (2 * X ^ 2 - 6 * X ^ 3 + 6 * X ^ 4 - 2 * X ^ 5 : PowerSeries ℚ) = 4 * X - 18 * X ^ 2 + 24 * X ^ 3 - 10 * X ^ 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl2 : derivative ℚ (1 - 2 * X + 2 * X ^ 2 - 3 * X ^ 3 + X ^ 4 : PowerSeries ℚ) = -2 + 4 * X - 9 * X ^ 2 + 4 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl3 : derivative ℚ (1 - 4 * X + 4 * X ^ 2 + 2 * X ^ 3 - 6 * X ^ 4 + 9 * X ^ 6 - 6 * X ^ 7 + X ^ 8 : PowerSeries ℚ) = -4 + 8 * X + 6 * X ^ 2 - 24 * X ^ 3 + 54 * X ^ 5 - 42 * X ^ 6 + 8 * X ^ 7 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl4 : derivative ℚ (-1 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma hS' (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 4 * X + 4 * X ^ 2 + 2 * X ^ 3 - 6 * X ^ 4 + 9 * X ^ 6 - 6 * X ^ 7 + X ^ 8) (hG : (2 * X ^ 2 - 6 * X ^ 3 + 6 * X ^ 4 - 2 * X ^ 5) * G = 1 - 2 * X + 2 * X ^ 2 - 3 * X ^ 3 + X ^ 4 - S) : S ^ 2 = 1 - 4 * X + 4 * X ^ 2 + 2 * X ^ 3 - 6 * X ^ 4 + 9 * X ^ 6 - 6 * X ^ 7 + X ^ 8 := by
  linear_combination hS

lemma hG' (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 4 * X + 4 * X ^ 2 + 2 * X ^ 3 - 6 * X ^ 4 + 9 * X ^ 6 - 6 * X ^ 7 + X ^ 8) (hG : (2 * X ^ 2 - 6 * X ^ 3 + 6 * X ^ 4 - 2 * X ^ 5) * G = 1 - 2 * X + 2 * X ^ 2 - 3 * X ^ 3 + X ^ 4 - S) : (2 * X ^ 2 - 6 * X ^ 3 + 6 * X ^ 4 - 2 * X ^ 5) * G = (1 - 2 * X + 2 * X ^ 2 - 3 * X ^ 3 + X ^ 4) + (-1) * S := by
  linear_combination (1) * hG + (0) * hS

lemma hODE (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 4 * X + 4 * X ^ 2 + 2 * X ^ 3 - 6 * X ^ 4 + 9 * X ^ 6 - 6 * X ^ 7 + X ^ 8) (hG : (2 * X ^ 2 - 6 * X ^ 3 + 6 * X ^ 4 - 2 * X ^ 5) * G = 1 - 2 * X + 2 * X ^ 2 - 3 * X ^ 3 + X ^ 4 - S) : (-8 * X + 60 * X ^ 2 - 184 * X ^ 3 + 280 * X ^ 4 - 180 * X ^ 5 - 68 * X ^ 6 + 208 * X ^ 7 - 108 * X ^ 8 - 64 * X ^ 9 + 96 * X ^ 10 - 36 * X ^ 11 + 4 * X ^ 12) * G + (-4 * X ^ 2 + 28 * X ^ 3 - 76 * X ^ 4 + 92 * X ^ 5 - 16 * X ^ 6 - 80 * X ^ 7 + 44 * X ^ 8 + 108 * X ^ 9 - 184 * X ^ 10 + 120 * X ^ 11 - 36 * X ^ 12 + 4 * X ^ 13) * derivative ℚ G = -8 * X + 48 * X ^ 2 - 112 * X ^ 3 + 96 * X ^ 4 + 48 * X ^ 5 - 160 * X ^ 6 + 128 * X ^ 7 - 48 * X ^ 8 + 8 * X ^ 9 := by
  have h := ode S (1 - 4 * X + 4 * X ^ 2 + 2 * X ^ 3 - 6 * X ^ 4 + 9 * X ^ 6 - 6 * X ^ 7 + X ^ 8) (2 * X ^ 2 - 6 * X ^ 3 + 6 * X ^ 4 - 2 * X ^ 5) (1 - 2 * X + 2 * X ^ 2 - 3 * X ^ 3 + X ^ 4) (-1) G (hS' S G hS hG) (hG' S G hS hG)
  simp only [dl1, dl2, dl3, dl4] at h
  linear_combination h

lemma hu : (4 - 8 * X + 4 * X ^ 2 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma hT (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 4 * X + 4 * X ^ 2 + 2 * X ^ 3 - 6 * X ^ 4 + 9 * X ^ 6 - 6 * X ^ 7 + X ^ 8) (hG : (2 * X ^ 2 - 6 * X ^ 3 + 6 * X ^ 4 - 2 * X ^ 5) * G = 1 - 2 * X + 2 * X ^ 2 - 3 * X ^ 3 + X ^ 4 - S) : (2 - 11 * X + 22 * X ^ 2 - 15 * X ^ 3 - 7 * X ^ 4 + 18 * X ^ 5 - 9 * X ^ 6 - 9 * X ^ 7 + 7 * X ^ 8 - X ^ 9) * G + (X - 5 * X ^ 2 + 8 * X ^ 3 - 2 * X ^ 4 - 8 * X ^ 5 + 6 * X ^ 6 + 9 * X ^ 7 - 15 * X ^ 8 + 7 * X ^ 9 - X ^ 10) * derivative ℚ G - (2 - 8 * X + 10 * X ^ 2 + 4 * X ^ 3 - 14 * X ^ 4 + 8 * X ^ 5 - 2 * X ^ 6) = 0 := by
  have h0 := hODE S G hS hG
  have hc : (X ^ 1 * (4 - 8 * X + 4 * X ^ 2) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu
  have hm : (X ^ 1 * (4 - 8 * X + 4 * X ^ 2)) * ((2 - 11 * X + 22 * X ^ 2 - 15 * X ^ 3 - 7 * X ^ 4 + 18 * X ^ 5 - 9 * X ^ 6 - 9 * X ^ 7 + 7 * X ^ 8 - X ^ 9) * G + (X - 5 * X ^ 2 + 8 * X ^ 3 - 2 * X ^ 4 - 8 * X ^ 5 + 6 * X ^ 6 + 9 * X ^ 7 - 15 * X ^ 8 + 7 * X ^ 9 - X ^ 10) * derivative ℚ G - (2 - 8 * X + 10 * X ^ 2 + 4 * X ^ 3 - 14 * X ^ 4 + 8 * X ^ 5 - 2 * X ^ 6)) = 0 := by
    linear_combination (-1) * h0
  exact (mul_eq_zero.mp hm).resolve_left hc

lemma hTC (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 4 * X + 4 * X ^ 2 + 2 * X ^ 3 - 6 * X ^ 4 + 9 * X ^ 6 - 6 * X ^ 7 + X ^ 8) (hG : (2 * X ^ 2 - 6 * X ^ 3 + 6 * X ^ 4 - 2 * X ^ 5) * G = 1 - 2 * X + 2 * X ^ 2 - 3 * X ^ 3 + X ^ 4 - S) : C (2 : ℚ) * (X ^ 0 * (G)) + C (-11 : ℚ) * (X ^ 1 * (G)) + C (22 : ℚ) * (X ^ 2 * (G)) + C (-15 : ℚ) * (X ^ 3 * (G)) + C (-7 : ℚ) * (X ^ 4 * (G)) + C (18 : ℚ) * (X ^ 5 * (G)) + C (-9 : ℚ) * (X ^ 6 * (G)) + C (-9 : ℚ) * (X ^ 7 * (G)) + C (7 : ℚ) * (X ^ 8 * (G)) + C (-1 : ℚ) * (X ^ 9 * (G)) + C (1 : ℚ) * (X ^ 0 * (X * derivative ℚ G)) + C (-5 : ℚ) * (X ^ 1 * (X * derivative ℚ G)) + C (8 : ℚ) * (X ^ 2 * (X * derivative ℚ G)) + C (-2 : ℚ) * (X ^ 3 * (X * derivative ℚ G)) + C (-8 : ℚ) * (X ^ 4 * (X * derivative ℚ G)) + C (6 : ℚ) * (X ^ 5 * (X * derivative ℚ G)) + C (9 : ℚ) * (X ^ 6 * (X * derivative ℚ G)) + C (-15 : ℚ) * (X ^ 7 * (X * derivative ℚ G)) + C (7 : ℚ) * (X ^ 8 * (X * derivative ℚ G)) + C (-1 : ℚ) * (X ^ 9 * (X * derivative ℚ G)) - (C (2 : ℚ) * X ^ 0 + C (-8 : ℚ) * X ^ 1 + C (10 : ℚ) * X ^ 2 + C (4 : ℚ) * X ^ 3 + C (-14 : ℚ) * X ^ 4 + C (8 : ℚ) * X ^ 5 + C (-2 : ℚ) * X ^ 6) = 0 := by
  have h := hT S G hS hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h

lemma hrec (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 4 * X + 4 * X ^ 2 + 2 * X ^ 3 - 6 * X ^ 4 + 9 * X ^ 6 - 6 * X ^ 7 + X ^ 8) (hG : (2 * X ^ 2 - 6 * X ^ 3 + 6 * X ^ 4 - 2 * X ^ 5) * G = 1 - 2 * X + 2 * X ^ 2 - 3 * X ^ 3 + X ^ 4 - S) (N : ℕ) : ((2) * ((N : ℚ) + 9) ^ 0 + (1) * ((N : ℚ) + 9) ^ 1) * coeff (N + 9) G + ((-6) * ((N : ℚ) + 9) ^ 0 + (-5) * ((N : ℚ) + 9) ^ 1) * coeff (N + 8) G + ((6) * ((N : ℚ) + 9) ^ 0 + (8) * ((N : ℚ) + 9) ^ 1) * coeff (N + 7) G + ((-9) * ((N : ℚ) + 9) ^ 0 + (-2) * ((N : ℚ) + 9) ^ 1) * coeff (N + 6) G + ((25) * ((N : ℚ) + 9) ^ 0 + (-8) * ((N : ℚ) + 9) ^ 1) * coeff (N + 5) G + ((-12) * ((N : ℚ) + 9) ^ 0 + (6) * ((N : ℚ) + 9) ^ 1) * coeff (N + 4) G + ((-63) * ((N : ℚ) + 9) ^ 0 + (9) * ((N : ℚ) + 9) ^ 1) * coeff (N + 3) G + ((96) * ((N : ℚ) + 9) ^ 0 + (-15) * ((N : ℚ) + 9) ^ 1) * coeff (N + 2) G + ((-49) * ((N : ℚ) + 9) ^ 0 + (7) * ((N : ℚ) + 9) ^ 1) * coeff (N + 1) G + ((8) * ((N : ℚ) + 9) ^ 0 + (-1) * ((N : ℚ) + 9) ^ 1) * coeff (N + 0) G = 0 := by
  have h := congrArg (coeff (N + 9)) (hTC S G hS hG)
  have e0_0 : coeff (N + 9) (X ^ 0 * (G)) = ((N : ℚ) + 9) ^ 0 * coeff (N + 9) G := by
    rw [show N + 9 = N + 9 + 0 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e1_0 : coeff (N + 9) (X ^ 1 * (G)) = ((N : ℚ) + 8) ^ 0 * coeff (N + 8) G := by
    rw [show N + 9 = N + 8 + 1 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e2_0 : coeff (N + 9) (X ^ 2 * (G)) = ((N : ℚ) + 7) ^ 0 * coeff (N + 7) G := by
    rw [show N + 9 = N + 7 + 2 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e3_0 : coeff (N + 9) (X ^ 3 * (G)) = ((N : ℚ) + 6) ^ 0 * coeff (N + 6) G := by
    rw [show N + 9 = N + 6 + 3 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e4_0 : coeff (N + 9) (X ^ 4 * (G)) = ((N : ℚ) + 5) ^ 0 * coeff (N + 5) G := by
    rw [show N + 9 = N + 5 + 4 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e5_0 : coeff (N + 9) (X ^ 5 * (G)) = ((N : ℚ) + 4) ^ 0 * coeff (N + 4) G := by
    rw [show N + 9 = N + 4 + 5 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e6_0 : coeff (N + 9) (X ^ 6 * (G)) = ((N : ℚ) + 3) ^ 0 * coeff (N + 3) G := by
    rw [show N + 9 = N + 3 + 6 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e7_0 : coeff (N + 9) (X ^ 7 * (G)) = ((N : ℚ) + 2) ^ 0 * coeff (N + 2) G := by
    rw [show N + 9 = N + 2 + 7 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e8_0 : coeff (N + 9) (X ^ 8 * (G)) = ((N : ℚ) + 1) ^ 0 * coeff (N + 1) G := by
    rw [show N + 9 = N + 1 + 8 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e9_0 : coeff (N + 9) (X ^ 9 * (G)) = ((N : ℚ) + 0) ^ 0 * coeff (N + 0) G := by
    rw [show N + 9 = N + 0 + 9 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e0_1 : coeff (N + 9) (X ^ 0 * (X * derivative ℚ G)) = ((N : ℚ) + 9) ^ 1 * coeff (N + 9) G := by
    rw [show N + 9 = N + 9 + 0 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e1_1 : coeff (N + 9) (X ^ 1 * (X * derivative ℚ G)) = ((N : ℚ) + 8) ^ 1 * coeff (N + 8) G := by
    rw [show N + 9 = N + 8 + 1 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e2_1 : coeff (N + 9) (X ^ 2 * (X * derivative ℚ G)) = ((N : ℚ) + 7) ^ 1 * coeff (N + 7) G := by
    rw [show N + 9 = N + 7 + 2 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e3_1 : coeff (N + 9) (X ^ 3 * (X * derivative ℚ G)) = ((N : ℚ) + 6) ^ 1 * coeff (N + 6) G := by
    rw [show N + 9 = N + 6 + 3 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e4_1 : coeff (N + 9) (X ^ 4 * (X * derivative ℚ G)) = ((N : ℚ) + 5) ^ 1 * coeff (N + 5) G := by
    rw [show N + 9 = N + 5 + 4 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e5_1 : coeff (N + 9) (X ^ 5 * (X * derivative ℚ G)) = ((N : ℚ) + 4) ^ 1 * coeff (N + 4) G := by
    rw [show N + 9 = N + 4 + 5 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e6_1 : coeff (N + 9) (X ^ 6 * (X * derivative ℚ G)) = ((N : ℚ) + 3) ^ 1 * coeff (N + 3) G := by
    rw [show N + 9 = N + 3 + 6 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e7_1 : coeff (N + 9) (X ^ 7 * (X * derivative ℚ G)) = ((N : ℚ) + 2) ^ 1 * coeff (N + 2) G := by
    rw [show N + 9 = N + 2 + 7 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e8_1 : coeff (N + 9) (X ^ 8 * (X * derivative ℚ G)) = ((N : ℚ) + 1) ^ 1 * coeff (N + 1) G := by
    rw [show N + 9 = N + 1 + 8 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e9_1 : coeff (N + 9) (X ^ 9 * (X * derivative ℚ G)) = ((N : ℚ) + 0) ^ 1 * coeff (N + 0) G := by
    rw [show N + 9 = N + 0 + 9 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have s0 : coeff (N + 9) (X ^ 0 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s1 : coeff (N + 9) (X ^ 1 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s2 : coeff (N + 9) (X ^ 2 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s3 : coeff (N + 9) (X ^ 3 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s4 : coeff (N + 9) (X ^ 4 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s5 : coeff (N + 9) (X ^ 5 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s6 : coeff (N + 9) (X ^ 6 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [map_add, map_sub, coeff_C_mul, e0_0, e1_0, e2_0, e3_0, e4_0, e5_0, e6_0, e7_0, e8_0, e9_0, e0_1, e1_1, e2_1, e3_1, e4_1, e5_1, e6_1, e7_1, e8_1, e9_1, s0, s1, s2, s3, s4, s5, s6, map_zero, mul_zero, sub_zero, add_zero] at h
  linear_combination h

end OMA.P190160

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a190160.main := by
  intro G hG0 n hn
  have hS : (1 - 2 * X + 2 * X ^ 2 - 3 * X ^ 3 + X ^ 4 - (2 * X ^ 2 - 6 * X ^ 3 + 6 * X ^ 4 - 2 * X ^ 5) * G) ^ 2 = 1 - 4 * X + 4 * X ^ 2 + 2 * X ^ 3 - 6 * X ^ 4 + 9 * X ^ 6 - 6 * X ^ 7 + X ^ 8 := by
    linear_combination (-(4 * (X ^ 2 - 3 * X ^ 3 + 3 * X ^ 4 - X ^ 5))) * hG0
  have hG : (2 * X ^ 2 - 6 * X ^ 3 + 6 * X ^ 4 - 2 * X ^ 5) * G = 1 - 2 * X + 2 * X ^ 2 - 3 * X ^ 3 + X ^ 4 - (1 - 2 * X + 2 * X ^ 2 - 3 * X ^ 3 + X ^ 4 - (2 * X ^ 2 - 6 * X ^ 3 + 6 * X ^ 4 - 2 * X ^ 5) * G) := by
    ring
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 9 := ⟨n - 9, by omega⟩
  have h := OMA.P190160.hrec (1 - 2 * X + 2 * X ^ 2 - 3 * X ^ 3 + X ^ 4 - (2 * X ^ 2 - 6 * X ^ 3 + 6 * X ^ 4 - 2 * X ^ 5) * G) G hS hG N
  have t1 : N + 9 - 1 = N + 8 := by omega
  have t2 : N + 9 - 2 = N + 7 := by omega
  have t3 : N + 9 - 3 = N + 6 := by omega
  have t4 : N + 9 - 4 = N + 5 := by omega
  have t5 : N + 9 - 5 = N + 4 := by omega
  have t6 : N + 9 - 6 = N + 3 := by omega
  have t7 : N + 9 - 7 = N + 2 := by omega
  have t8 : N + 9 - 8 = N + 1 := by omega
  have t9 : N + 9 - 9 = N + 0 := by omega
  simp only [t1, t2, t3, t4, t5, t6, t7, t8, t9]
  push_cast
  linear_combination h
