import OMAStatements.S_oeis_a171847
import Mathlib

namespace OMA.P171847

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

lemma dl1 : derivative ℚ (2 * X ^ 2 - 4 * X ^ 3 - 2 * X ^ 4 - 4 * X ^ 5 + 2 * X ^ 6 : PowerSeries ℚ) = 4 * X - 12 * X ^ 2 - 8 * X ^ 3 - 20 * X ^ 4 + 12 * X ^ 5 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl2 : derivative ℚ (1 - 2 * X + X ^ 2 - 2 * X ^ 3 - X ^ 4 : PowerSeries ℚ) = -2 + 2 * X - 6 * X ^ 2 - 4 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl3 : derivative ℚ (1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4 : PowerSeries ℚ) = -2 - 2 * X - 6 * X ^ 2 + 4 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl4 : derivative ℚ (-1 + X - X ^ 2 : PowerSeries ℚ) = 1 - 2 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma hS' (S G : PowerSeries ℚ) (hS : S ^ 2 = (1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) (hG : 2 * X ^ 2 * (1 + X + X ^ 2) * (1 - 3 * X + X ^ 2) * G = (1 - X + X ^ 2) * (1 - X + X ^ 2 - S) - 2 * X ^ 2 * (1 + X ^ 2)) : S ^ 2 = 1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4 := by
  linear_combination hS

lemma hG' (S G : PowerSeries ℚ) (hS : S ^ 2 = (1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) (hG : 2 * X ^ 2 * (1 + X + X ^ 2) * (1 - 3 * X + X ^ 2) * G = (1 - X + X ^ 2) * (1 - X + X ^ 2 - S) - 2 * X ^ 2 * (1 + X ^ 2)) : (2 * X ^ 2 - 4 * X ^ 3 - 2 * X ^ 4 - 4 * X ^ 5 + 2 * X ^ 6) * G = (1 - 2 * X + X ^ 2 - 2 * X ^ 3 - X ^ 4) + (-1 + X - X ^ 2) * S := by
  linear_combination (1) * hG + (0) * hS

lemma hODE (S G : PowerSeries ℚ) (hS : S ^ 2 = (1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) (hG : 2 * X ^ 2 * (1 + X + X ^ 2) * (1 - 3 * X + X ^ 2) * G = (1 - X + X ^ 2) * (1 - X + X ^ 2 - S) - 2 * X ^ 2 * (1 + X ^ 2)) : (-8 * X + 40 * X ^ 2 - 40 * X ^ 3 + 16 * X ^ 4 - 136 * X ^ 5 + 88 * X ^ 6 - 72 * X ^ 7 + 80 * X ^ 8 - 72 * X ^ 9 + 40 * X ^ 10 - 8 * X ^ 11) * G + (-4 * X ^ 2 + 20 * X ^ 3 - 28 * X ^ 4 + 24 * X ^ 5 - 52 * X ^ 6 + 44 * X ^ 7 - 52 * X ^ 8 + 24 * X ^ 9 - 28 * X ^ 10 + 20 * X ^ 11 - 4 * X ^ 12) * derivative ℚ G = -40 * X ^ 4 + 32 * X ^ 5 - 24 * X ^ 6 + 16 * X ^ 7 - 8 * X ^ 8 := by
  have h := ode S (1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4) (2 * X ^ 2 - 4 * X ^ 3 - 2 * X ^ 4 - 4 * X ^ 5 + 2 * X ^ 6) (1 - 2 * X + X ^ 2 - 2 * X ^ 3 - X ^ 4) (-1 + X - X ^ 2) G (hS' S G hS hG) (hG' S G hS hG)
  simp only [dl1, dl2, dl3, dl4] at h
  linear_combination h

lemma hu : (4 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma hT (S G : PowerSeries ℚ) (hS : S ^ 2 = (1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) (hG : 2 * X ^ 2 * (1 + X + X ^ 2) * (1 - 3 * X + X ^ 2) * G = (1 - X + X ^ 2) * (1 - X + X ^ 2 - S) - 2 * X ^ 2 * (1 + X ^ 2)) : (2 - 10 * X + 10 * X ^ 2 - 4 * X ^ 3 + 34 * X ^ 4 - 22 * X ^ 5 + 18 * X ^ 6 - 20 * X ^ 7 + 18 * X ^ 8 - 10 * X ^ 9 + 2 * X ^ 10) * G + (X - 5 * X ^ 2 + 7 * X ^ 3 - 6 * X ^ 4 + 13 * X ^ 5 - 11 * X ^ 6 + 13 * X ^ 7 - 6 * X ^ 8 + 7 * X ^ 9 - 5 * X ^ 10 + X ^ 11) * derivative ℚ G - (10 * X ^ 3 - 8 * X ^ 4 + 6 * X ^ 5 - 4 * X ^ 6 + 2 * X ^ 7) = 0 := by
  have h0 := hODE S G hS hG
  have hc : (X ^ 1 * (4) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu
  have hm : (X ^ 1 * (4)) * ((2 - 10 * X + 10 * X ^ 2 - 4 * X ^ 3 + 34 * X ^ 4 - 22 * X ^ 5 + 18 * X ^ 6 - 20 * X ^ 7 + 18 * X ^ 8 - 10 * X ^ 9 + 2 * X ^ 10) * G + (X - 5 * X ^ 2 + 7 * X ^ 3 - 6 * X ^ 4 + 13 * X ^ 5 - 11 * X ^ 6 + 13 * X ^ 7 - 6 * X ^ 8 + 7 * X ^ 9 - 5 * X ^ 10 + X ^ 11) * derivative ℚ G - (10 * X ^ 3 - 8 * X ^ 4 + 6 * X ^ 5 - 4 * X ^ 6 + 2 * X ^ 7)) = 0 := by
    linear_combination (-1) * h0
  exact (mul_eq_zero.mp hm).resolve_left hc

lemma hTC (S G : PowerSeries ℚ) (hS : S ^ 2 = (1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) (hG : 2 * X ^ 2 * (1 + X + X ^ 2) * (1 - 3 * X + X ^ 2) * G = (1 - X + X ^ 2) * (1 - X + X ^ 2 - S) - 2 * X ^ 2 * (1 + X ^ 2)) : C (2 : ℚ) * (X ^ 0 * (G)) + C (-10 : ℚ) * (X ^ 1 * (G)) + C (10 : ℚ) * (X ^ 2 * (G)) + C (-4 : ℚ) * (X ^ 3 * (G)) + C (34 : ℚ) * (X ^ 4 * (G)) + C (-22 : ℚ) * (X ^ 5 * (G)) + C (18 : ℚ) * (X ^ 6 * (G)) + C (-20 : ℚ) * (X ^ 7 * (G)) + C (18 : ℚ) * (X ^ 8 * (G)) + C (-10 : ℚ) * (X ^ 9 * (G)) + C (2 : ℚ) * (X ^ 10 * (G)) + C (1 : ℚ) * (X ^ 0 * (X * derivative ℚ G)) + C (-5 : ℚ) * (X ^ 1 * (X * derivative ℚ G)) + C (7 : ℚ) * (X ^ 2 * (X * derivative ℚ G)) + C (-6 : ℚ) * (X ^ 3 * (X * derivative ℚ G)) + C (13 : ℚ) * (X ^ 4 * (X * derivative ℚ G)) + C (-11 : ℚ) * (X ^ 5 * (X * derivative ℚ G)) + C (13 : ℚ) * (X ^ 6 * (X * derivative ℚ G)) + C (-6 : ℚ) * (X ^ 7 * (X * derivative ℚ G)) + C (7 : ℚ) * (X ^ 8 * (X * derivative ℚ G)) + C (-5 : ℚ) * (X ^ 9 * (X * derivative ℚ G)) + C (1 : ℚ) * (X ^ 10 * (X * derivative ℚ G)) - (C (10 : ℚ) * X ^ 3 + C (-8 : ℚ) * X ^ 4 + C (6 : ℚ) * X ^ 5 + C (-4 : ℚ) * X ^ 6 + C (2 : ℚ) * X ^ 7) = 0 := by
  have h := hT S G hS hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h

lemma hrec (S G : PowerSeries ℚ) (hS : S ^ 2 = (1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) (hG : 2 * X ^ 2 * (1 + X + X ^ 2) * (1 - 3 * X + X ^ 2) * G = (1 - X + X ^ 2) * (1 - X + X ^ 2 - S) - 2 * X ^ 2 * (1 + X ^ 2)) (N : ℕ) : ((2) * ((N : ℚ) + 10) ^ 0 + (1) * ((N : ℚ) + 10) ^ 1) * coeff (N + 10) G + ((-5) * ((N : ℚ) + 10) ^ 0 + (-5) * ((N : ℚ) + 10) ^ 1) * coeff (N + 9) G + ((-4) * ((N : ℚ) + 10) ^ 0 + (7) * ((N : ℚ) + 10) ^ 1) * coeff (N + 8) G + ((14) * ((N : ℚ) + 10) ^ 0 + (-6) * ((N : ℚ) + 10) ^ 1) * coeff (N + 7) G + ((-18) * ((N : ℚ) + 10) ^ 0 + (13) * ((N : ℚ) + 10) ^ 1) * coeff (N + 6) G + ((33) * ((N : ℚ) + 10) ^ 0 + (-11) * ((N : ℚ) + 10) ^ 1) * coeff (N + 5) G + ((-60) * ((N : ℚ) + 10) ^ 0 + (13) * ((N : ℚ) + 10) ^ 1) * coeff (N + 4) G + ((22) * ((N : ℚ) + 10) ^ 0 + (-6) * ((N : ℚ) + 10) ^ 1) * coeff (N + 3) G + ((-38) * ((N : ℚ) + 10) ^ 0 + (7) * ((N : ℚ) + 10) ^ 1) * coeff (N + 2) G + ((35) * ((N : ℚ) + 10) ^ 0 + (-5) * ((N : ℚ) + 10) ^ 1) * coeff (N + 1) G + ((-8) * ((N : ℚ) + 10) ^ 0 + (1) * ((N : ℚ) + 10) ^ 1) * coeff (N + 0) G = 0 := by
  have h := congrArg (coeff (N + 10)) (hTC S G hS hG)
  have e0_0 : coeff (N + 10) (X ^ 0 * (G)) = ((N : ℚ) + 10) ^ 0 * coeff (N + 10) G := by
    rw [show N + 10 = N + 10 + 0 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e1_0 : coeff (N + 10) (X ^ 1 * (G)) = ((N : ℚ) + 9) ^ 0 * coeff (N + 9) G := by
    rw [show N + 10 = N + 9 + 1 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e2_0 : coeff (N + 10) (X ^ 2 * (G)) = ((N : ℚ) + 8) ^ 0 * coeff (N + 8) G := by
    rw [show N + 10 = N + 8 + 2 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e3_0 : coeff (N + 10) (X ^ 3 * (G)) = ((N : ℚ) + 7) ^ 0 * coeff (N + 7) G := by
    rw [show N + 10 = N + 7 + 3 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e4_0 : coeff (N + 10) (X ^ 4 * (G)) = ((N : ℚ) + 6) ^ 0 * coeff (N + 6) G := by
    rw [show N + 10 = N + 6 + 4 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e5_0 : coeff (N + 10) (X ^ 5 * (G)) = ((N : ℚ) + 5) ^ 0 * coeff (N + 5) G := by
    rw [show N + 10 = N + 5 + 5 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e6_0 : coeff (N + 10) (X ^ 6 * (G)) = ((N : ℚ) + 4) ^ 0 * coeff (N + 4) G := by
    rw [show N + 10 = N + 4 + 6 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e7_0 : coeff (N + 10) (X ^ 7 * (G)) = ((N : ℚ) + 3) ^ 0 * coeff (N + 3) G := by
    rw [show N + 10 = N + 3 + 7 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e8_0 : coeff (N + 10) (X ^ 8 * (G)) = ((N : ℚ) + 2) ^ 0 * coeff (N + 2) G := by
    rw [show N + 10 = N + 2 + 8 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e9_0 : coeff (N + 10) (X ^ 9 * (G)) = ((N : ℚ) + 1) ^ 0 * coeff (N + 1) G := by
    rw [show N + 10 = N + 1 + 9 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e10_0 : coeff (N + 10) (X ^ 10 * (G)) = ((N : ℚ) + 0) ^ 0 * coeff (N + 0) G := by
    rw [show N + 10 = N + 0 + 10 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e0_1 : coeff (N + 10) (X ^ 0 * (X * derivative ℚ G)) = ((N : ℚ) + 10) ^ 1 * coeff (N + 10) G := by
    rw [show N + 10 = N + 10 + 0 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e1_1 : coeff (N + 10) (X ^ 1 * (X * derivative ℚ G)) = ((N : ℚ) + 9) ^ 1 * coeff (N + 9) G := by
    rw [show N + 10 = N + 9 + 1 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e2_1 : coeff (N + 10) (X ^ 2 * (X * derivative ℚ G)) = ((N : ℚ) + 8) ^ 1 * coeff (N + 8) G := by
    rw [show N + 10 = N + 8 + 2 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e3_1 : coeff (N + 10) (X ^ 3 * (X * derivative ℚ G)) = ((N : ℚ) + 7) ^ 1 * coeff (N + 7) G := by
    rw [show N + 10 = N + 7 + 3 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e4_1 : coeff (N + 10) (X ^ 4 * (X * derivative ℚ G)) = ((N : ℚ) + 6) ^ 1 * coeff (N + 6) G := by
    rw [show N + 10 = N + 6 + 4 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e5_1 : coeff (N + 10) (X ^ 5 * (X * derivative ℚ G)) = ((N : ℚ) + 5) ^ 1 * coeff (N + 5) G := by
    rw [show N + 10 = N + 5 + 5 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e6_1 : coeff (N + 10) (X ^ 6 * (X * derivative ℚ G)) = ((N : ℚ) + 4) ^ 1 * coeff (N + 4) G := by
    rw [show N + 10 = N + 4 + 6 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e7_1 : coeff (N + 10) (X ^ 7 * (X * derivative ℚ G)) = ((N : ℚ) + 3) ^ 1 * coeff (N + 3) G := by
    rw [show N + 10 = N + 3 + 7 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e8_1 : coeff (N + 10) (X ^ 8 * (X * derivative ℚ G)) = ((N : ℚ) + 2) ^ 1 * coeff (N + 2) G := by
    rw [show N + 10 = N + 2 + 8 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e9_1 : coeff (N + 10) (X ^ 9 * (X * derivative ℚ G)) = ((N : ℚ) + 1) ^ 1 * coeff (N + 1) G := by
    rw [show N + 10 = N + 1 + 9 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e10_1 : coeff (N + 10) (X ^ 10 * (X * derivative ℚ G)) = ((N : ℚ) + 0) ^ 1 * coeff (N + 0) G := by
    rw [show N + 10 = N + 0 + 10 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have s3 : coeff (N + 10) (X ^ 3 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s4 : coeff (N + 10) (X ^ 4 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s5 : coeff (N + 10) (X ^ 5 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s6 : coeff (N + 10) (X ^ 6 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s7 : coeff (N + 10) (X ^ 7 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [map_add, map_sub, coeff_C_mul, e0_0, e1_0, e2_0, e3_0, e4_0, e5_0, e6_0, e7_0, e8_0, e9_0, e10_0, e0_1, e1_1, e2_1, e3_1, e4_1, e5_1, e6_1, e7_1, e8_1, e9_1, e10_1, s3, s4, s5, s6, s7, map_zero, mul_zero, sub_zero, add_zero] at h
  linear_combination h

end OMA.P171847

theorem OMA.solution : type_of% @OMA.S_oeis_a171847.main := by
  intro S G hS _ hG n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 10 := ⟨n - 10, by omega⟩
  have h := OMA.P171847.hrec S G hS hG N
  have t1 : N + 10 - 1 = N + 9 := by omega
  have t2 : N + 10 - 2 = N + 8 := by omega
  have t3 : N + 10 - 3 = N + 7 := by omega
  have t4 : N + 10 - 4 = N + 6 := by omega
  have t5 : N + 10 - 5 = N + 5 := by omega
  have t6 : N + 10 - 6 = N + 4 := by omega
  have t7 : N + 10 - 7 = N + 3 := by omega
  have t8 : N + 10 - 8 = N + 2 := by omega
  have t9 : N + 10 - 9 = N + 1 := by omega
  have t10 : N + 10 - 10 = N + 0 := by omega
  simp only [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10]
  push_cast
  linear_combination h
