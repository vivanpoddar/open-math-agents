import OMAStatements.S_oeis_a134424
import Mathlib

namespace OMA.P134424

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

lemma dl1 : derivative ℚ (2 * X ^ 2 - 4 * X ^ 3 - 10 * X ^ 4 + 4 * X ^ 5 + 2 * X ^ 6 : PowerSeries ℚ) = 4 * X - 12 * X ^ 2 - 40 * X ^ 3 + 20 * X ^ 4 + 12 * X ^ 5 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl2 : derivative ℚ (1 - 2 * X - 2 * X ^ 2 - 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6 : PowerSeries ℚ) = -2 - 4 * X - 8 * X ^ 3 + 10 * X ^ 4 + 6 * X ^ 5 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl3 : derivative ℚ (1 - 2 * X - 5 * X ^ 2 + 2 * X ^ 3 + X ^ 4 : PowerSeries ℚ) = -2 - 10 * X + 6 * X ^ 2 + 4 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl4 : derivative ℚ (-1 + X + X ^ 3 + X ^ 4 : PowerSeries ℚ) = 1 + 3 * X ^ 2 + 4 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl5 : derivative ℚ (-4 * X ^ 2 + 20 * X ^ 3 + 8 * X ^ 4 - 116 * X ^ 5 + 8 * X ^ 6 + 132 * X ^ 7 + 132 * X ^ 9 - 8 * X ^ 10 - 116 * X ^ 11 - 8 * X ^ 12 + 20 * X ^ 13 + 4 * X ^ 14 : PowerSeries ℚ) = -8 * X + 60 * X ^ 2 + 32 * X ^ 3 - 580 * X ^ 4 + 48 * X ^ 5 + 924 * X ^ 6 + 1188 * X ^ 8 - 80 * X ^ 9 - 1276 * X ^ 10 - 96 * X ^ 11 + 260 * X ^ 12 + 56 * X ^ 13 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl6 : derivative ℚ (-8 * X + 40 * X ^ 2 + 40 * X ^ 3 - 304 * X ^ 4 - 56 * X ^ 5 + 504 * X ^ 6 - 120 * X ^ 7 - 240 * X ^ 8 - 72 * X ^ 9 + 72 * X ^ 10 + 24 * X ^ 11 : PowerSeries ℚ) = -8 + 80 * X + 120 * X ^ 2 - 1216 * X ^ 3 - 280 * X ^ 4 + 3024 * X ^ 5 - 840 * X ^ 6 - 1920 * X ^ 7 - 648 * X ^ 8 + 720 * X ^ 9 + 264 * X ^ 10 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl7 : derivative ℚ (-16 * X ^ 3 - 48 * X ^ 5 - 48 * X ^ 7 - 16 * X ^ 9 : PowerSeries ℚ) = -48 * X ^ 2 - 240 * X ^ 4 - 336 * X ^ 6 - 144 * X ^ 8 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma hS' (S G : PowerSeries ℚ) (hS : S ^ 2 = (1 + X - X ^ 2) * (1 - 3 * X - X ^ 2)) (hG : 2 * X ^ 2 * ((1 + X - X ^ 2) * (1 - 3 * X - X ^ 2)) * G = (1 + X ^ 2) * ((1 - X - X ^ 2) * (1 - X - X ^ 2 - S) - 2 * X ^ 2)) : S ^ 2 = 1 - 2 * X - 5 * X ^ 2 + 2 * X ^ 3 + X ^ 4 := by
  linear_combination hS

lemma hG' (S G : PowerSeries ℚ) (hS : S ^ 2 = (1 + X - X ^ 2) * (1 - 3 * X - X ^ 2)) (hG : 2 * X ^ 2 * ((1 + X - X ^ 2) * (1 - 3 * X - X ^ 2)) * G = (1 + X ^ 2) * ((1 - X - X ^ 2) * (1 - X - X ^ 2 - S) - 2 * X ^ 2)) : (2 * X ^ 2 - 4 * X ^ 3 - 10 * X ^ 4 + 4 * X ^ 5 + 2 * X ^ 6) * G = (1 - 2 * X - 2 * X ^ 2 - 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6) + (-1 + X + X ^ 3 + X ^ 4) * S := by
  linear_combination (1) * hG + (0) * hS

lemma hODE (S G : PowerSeries ℚ) (hS : S ^ 2 = (1 + X - X ^ 2) * (1 - 3 * X - X ^ 2)) (hG : 2 * X ^ 2 * ((1 + X - X ^ 2) * (1 - 3 * X - X ^ 2)) * G = (1 + X ^ 2) * ((1 - X - X ^ 2) * (1 - X - X ^ 2 - S) - 2 * X ^ 2)) : (-8 * X + 40 * X ^ 2 + 40 * X ^ 3 - 304 * X ^ 4 - 56 * X ^ 5 + 504 * X ^ 6 - 120 * X ^ 7 - 240 * X ^ 8 - 72 * X ^ 9 + 72 * X ^ 10 + 24 * X ^ 11) * G + (-4 * X ^ 2 + 20 * X ^ 3 + 8 * X ^ 4 - 116 * X ^ 5 + 8 * X ^ 6 + 132 * X ^ 7 + 132 * X ^ 9 - 8 * X ^ 10 - 116 * X ^ 11 - 8 * X ^ 12 + 20 * X ^ 13 + 4 * X ^ 14) * derivative ℚ G = -16 * X ^ 3 - 48 * X ^ 5 - 48 * X ^ 7 - 16 * X ^ 9 := by
  have h := ode S (1 - 2 * X - 5 * X ^ 2 + 2 * X ^ 3 + X ^ 4) (2 * X ^ 2 - 4 * X ^ 3 - 10 * X ^ 4 + 4 * X ^ 5 + 2 * X ^ 6) (1 - 2 * X - 2 * X ^ 2 - 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6) (-1 + X + X ^ 3 + X ^ 4) G (hS' S G hS hG) (hG' S G hS hG)
  simp only [dl1, dl2, dl3, dl4] at h
  linear_combination h

lemma hu : (-4 + 4 * X + 4 * X ^ 3 + 4 * X ^ 4 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma hT (S G : PowerSeries ℚ) (hS : S ^ 2 = (1 + X - X ^ 2) * (1 - 3 * X - X ^ 2)) (hG : 2 * X ^ 2 * ((1 + X - X ^ 2) * (1 - 3 * X - X ^ 2)) * G = (1 + X ^ 2) * ((1 - X - X ^ 2) * (1 - X - X ^ 2 - S) - 2 * X ^ 2)) : (14 + 244 * X - 812 * X ^ 2 - 1776 * X ^ 3 + 2430 * X ^ 4 + 2352 * X ^ 5 - 1248 * X ^ 6 - 756 * X ^ 7 + 42 * X ^ 8) * G + (-8 * X + 107 * X ^ 2 + 20 * X ^ 3 - 480 * X ^ 4 - 1584 * X ^ 5 - 705 * X ^ 6 + 2766 * X ^ 7 + 540 * X ^ 8 - 790 * X ^ 9 - 137 * X ^ 10 + 22 * X ^ 11) * derivative ℚ G + (-5 * X ^ 2 - 5 * X ^ 3 + 135 * X ^ 4 + 10 * X ^ 5 - 725 * X ^ 6 - 235 * X ^ 7 + 725 * X ^ 8 + 10 * X ^ 9 - 135 * X ^ 10 - 5 * X ^ 11 + 5 * X ^ 12) * derivative ℚ (derivative ℚ G) - (-12 * X ^ 2 + 288 * X ^ 3 + 288 * X ^ 5 + 12 * X ^ 6) = 0 := by
  have h0 := hODE S G hS hG
  have h1 := ode_d1 (-4 * X ^ 2 + 20 * X ^ 3 + 8 * X ^ 4 - 116 * X ^ 5 + 8 * X ^ 6 + 132 * X ^ 7 + 132 * X ^ 9 - 8 * X ^ 10 - 116 * X ^ 11 - 8 * X ^ 12 + 20 * X ^ 13 + 4 * X ^ 14) (-8 * X + 60 * X ^ 2 + 32 * X ^ 3 - 580 * X ^ 4 + 48 * X ^ 5 + 924 * X ^ 6 + 1188 * X ^ 8 - 80 * X ^ 9 - 1276 * X ^ 10 - 96 * X ^ 11 + 260 * X ^ 12 + 56 * X ^ 13) (-8 * X + 40 * X ^ 2 + 40 * X ^ 3 - 304 * X ^ 4 - 56 * X ^ 5 + 504 * X ^ 6 - 120 * X ^ 7 - 240 * X ^ 8 - 72 * X ^ 9 + 72 * X ^ 10 + 24 * X ^ 11) (-8 + 80 * X + 120 * X ^ 2 - 1216 * X ^ 3 - 280 * X ^ 4 + 3024 * X ^ 5 - 840 * X ^ 6 - 1920 * X ^ 7 - 648 * X ^ 8 + 720 * X ^ 9 + 264 * X ^ 10) (-16 * X ^ 3 - 48 * X ^ 5 - 48 * X ^ 7 - 16 * X ^ 9) (-48 * X ^ 2 - 240 * X ^ 4 - 336 * X ^ 6 - 144 * X ^ 8) G dl5 dl6 dl7 h0
  have hc : (X ^ 1 * (-4 + 4 * X + 4 * X ^ 3 + 4 * X ^ 4) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu
  have hm : (X ^ 1 * (-4 + 4 * X + 4 * X ^ 3 + 4 * X ^ 4)) * ((14 + 244 * X - 812 * X ^ 2 - 1776 * X ^ 3 + 2430 * X ^ 4 + 2352 * X ^ 5 - 1248 * X ^ 6 - 756 * X ^ 7 + 42 * X ^ 8) * G + (-8 * X + 107 * X ^ 2 + 20 * X ^ 3 - 480 * X ^ 4 - 1584 * X ^ 5 - 705 * X ^ 6 + 2766 * X ^ 7 + 540 * X ^ 8 - 790 * X ^ 9 - 137 * X ^ 10 + 22 * X ^ 11) * derivative ℚ G + (-5 * X ^ 2 - 5 * X ^ 3 + 135 * X ^ 4 + 10 * X ^ 5 - 725 * X ^ 6 - 235 * X ^ 7 + 725 * X ^ 8 + 10 * X ^ 9 - 135 * X ^ 10 - 5 * X ^ 11 + 5 * X ^ 12) * derivative ℚ (derivative ℚ G) - (-12 * X ^ 2 + 288 * X ^ 3 + 288 * X ^ 5 + 12 * X ^ 6)) = 0 := by
    linear_combination (12 + 150 * X - 48 * X ^ 2) * h0 + (-5 * X - 25 * X ^ 2 + 5 * X ^ 3) * h1
  exact (mul_eq_zero.mp hm).resolve_left hc

lemma hTC (S G : PowerSeries ℚ) (hS : S ^ 2 = (1 + X - X ^ 2) * (1 - 3 * X - X ^ 2)) (hG : 2 * X ^ 2 * ((1 + X - X ^ 2) * (1 - 3 * X - X ^ 2)) * G = (1 + X ^ 2) * ((1 - X - X ^ 2) * (1 - X - X ^ 2 - S) - 2 * X ^ 2)) : C (14 : ℚ) * (X ^ 0 * (G)) + C (244 : ℚ) * (X ^ 1 * (G)) + C (-812 : ℚ) * (X ^ 2 * (G)) + C (-1776 : ℚ) * (X ^ 3 * (G)) + C (2430 : ℚ) * (X ^ 4 * (G)) + C (2352 : ℚ) * (X ^ 5 * (G)) + C (-1248 : ℚ) * (X ^ 6 * (G)) + C (-756 : ℚ) * (X ^ 7 * (G)) + C (42 : ℚ) * (X ^ 8 * (G)) + C (-3 : ℚ) * (X ^ 0 * (X * derivative ℚ G)) + C (112 : ℚ) * (X ^ 1 * (X * derivative ℚ G)) + C (-115 : ℚ) * (X ^ 2 * (X * derivative ℚ G)) + C (-490 : ℚ) * (X ^ 3 * (X * derivative ℚ G)) + C (-859 : ℚ) * (X ^ 4 * (X * derivative ℚ G)) + C (-470 : ℚ) * (X ^ 5 * (X * derivative ℚ G)) + C (2041 : ℚ) * (X ^ 6 * (X * derivative ℚ G)) + C (530 : ℚ) * (X ^ 7 * (X * derivative ℚ G)) + C (-655 : ℚ) * (X ^ 8 * (X * derivative ℚ G)) + C (-132 : ℚ) * (X ^ 9 * (X * derivative ℚ G)) + C (17 : ℚ) * (X ^ 10 * (X * derivative ℚ G)) + C (-5 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) + C (-5 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) + C (135 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) + C (10 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ G))) + C (-725 : ℚ) * (X ^ 4 * (X * derivative ℚ (X * derivative ℚ G))) + C (-235 : ℚ) * (X ^ 5 * (X * derivative ℚ (X * derivative ℚ G))) + C (725 : ℚ) * (X ^ 6 * (X * derivative ℚ (X * derivative ℚ G))) + C (10 : ℚ) * (X ^ 7 * (X * derivative ℚ (X * derivative ℚ G))) + C (-135 : ℚ) * (X ^ 8 * (X * derivative ℚ (X * derivative ℚ G))) + C (-5 : ℚ) * (X ^ 9 * (X * derivative ℚ (X * derivative ℚ G))) + C (5 : ℚ) * (X ^ 10 * (X * derivative ℚ (X * derivative ℚ G))) - (C (-12 : ℚ) * X ^ 2 + C (288 : ℚ) * X ^ 3 + C (288 : ℚ) * X ^ 5 + C (12 : ℚ) * X ^ 6) = 0 := by
  have h := hT S G hS hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h + (-5 - 5 * X + 135 * X ^ 2 + 10 * X ^ 3 - 725 * X ^ 4 - 235 * X ^ 5 + 725 * X ^ 6 + 10 * X ^ 7 - 135 * X ^ 8 - 5 * X ^ 9 + 5 * X ^ 10) * theta2 G

lemma hrec (S G : PowerSeries ℚ) (hS : S ^ 2 = (1 + X - X ^ 2) * (1 - 3 * X - X ^ 2)) (hG : 2 * X ^ 2 * ((1 + X - X ^ 2) * (1 - 3 * X - X ^ 2)) * G = (1 + X ^ 2) * ((1 - X - X ^ 2) * (1 - X - X ^ 2 - S) - 2 * X ^ 2)) (N : ℕ) : ((14) * ((N : ℚ) + 10) ^ 0 + (-3) * ((N : ℚ) + 10) ^ 1 + (-5) * ((N : ℚ) + 10) ^ 2) * coeff (N + 10) G + ((127) * ((N : ℚ) + 10) ^ 0 + (122) * ((N : ℚ) + 10) ^ 1 + (-5) * ((N : ℚ) + 10) ^ 2) * coeff (N + 9) G + ((-42) * ((N : ℚ) + 10) ^ 0 + (-655) * ((N : ℚ) + 10) ^ 1 + (135) * ((N : ℚ) + 10) ^ 2) * coeff (N + 8) G + ((-216) * ((N : ℚ) + 10) ^ 0 + (-550) * ((N : ℚ) + 10) ^ 1 + (10) * ((N : ℚ) + 10) ^ 2) * coeff (N + 7) G + ((-5734) * ((N : ℚ) + 10) ^ 0 + (4941) * ((N : ℚ) + 10) ^ 1 + (-725) * ((N : ℚ) + 10) ^ 2) * coeff (N + 6) G + ((-1173) * ((N : ℚ) + 10) ^ 0 + (1880) * ((N : ℚ) + 10) ^ 1 + (-235) * ((N : ℚ) + 10) ^ 2) * coeff (N + 5) G + ((12606) * ((N : ℚ) + 10) ^ 0 + (-6659) * ((N : ℚ) + 10) ^ 1 + (725) * ((N : ℚ) + 10) ^ 2) * coeff (N + 4) G + ((-3976) * ((N : ℚ) + 10) ^ 0 + (390) * ((N : ℚ) + 10) ^ 1 + (10) * ((N : ℚ) + 10) ^ 2) * coeff (N + 3) G + ((-3358) * ((N : ℚ) + 10) ^ 0 + (1505) * ((N : ℚ) + 10) ^ 1 + (-135) * ((N : ℚ) + 10) ^ 2) * coeff (N + 2) G + ((783) * ((N : ℚ) + 10) ^ 0 + (-42) * ((N : ℚ) + 10) ^ 1 + (-5) * ((N : ℚ) + 10) ^ 2) * coeff (N + 1) G + ((330) * ((N : ℚ) + 10) ^ 0 + (-83) * ((N : ℚ) + 10) ^ 1 + (5) * ((N : ℚ) + 10) ^ 2) * coeff (N + 0) G = 0 := by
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
  have e0_2 : coeff (N + 10) (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 10) ^ 2 * coeff (N + 10) G := by
    rw [show N + 10 = N + 10 + 0 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e1_2 : coeff (N + 10) (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 9) ^ 2 * coeff (N + 9) G := by
    rw [show N + 10 = N + 9 + 1 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e2_2 : coeff (N + 10) (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 8) ^ 2 * coeff (N + 8) G := by
    rw [show N + 10 = N + 8 + 2 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e3_2 : coeff (N + 10) (X ^ 3 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 7) ^ 2 * coeff (N + 7) G := by
    rw [show N + 10 = N + 7 + 3 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e4_2 : coeff (N + 10) (X ^ 4 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 6) ^ 2 * coeff (N + 6) G := by
    rw [show N + 10 = N + 6 + 4 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e5_2 : coeff (N + 10) (X ^ 5 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 5) ^ 2 * coeff (N + 5) G := by
    rw [show N + 10 = N + 5 + 5 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e6_2 : coeff (N + 10) (X ^ 6 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 4) ^ 2 * coeff (N + 4) G := by
    rw [show N + 10 = N + 4 + 6 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e7_2 : coeff (N + 10) (X ^ 7 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 3) ^ 2 * coeff (N + 3) G := by
    rw [show N + 10 = N + 3 + 7 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e8_2 : coeff (N + 10) (X ^ 8 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 2) ^ 2 * coeff (N + 2) G := by
    rw [show N + 10 = N + 2 + 8 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e9_2 : coeff (N + 10) (X ^ 9 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 1) ^ 2 * coeff (N + 1) G := by
    rw [show N + 10 = N + 1 + 9 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e10_2 : coeff (N + 10) (X ^ 10 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 0) ^ 2 * coeff (N + 0) G := by
    rw [show N + 10 = N + 0 + 10 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have s2 : coeff (N + 10) (X ^ 2 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s3 : coeff (N + 10) (X ^ 3 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s5 : coeff (N + 10) (X ^ 5 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s6 : coeff (N + 10) (X ^ 6 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [map_add, map_sub, coeff_C_mul, e0_0, e1_0, e2_0, e3_0, e4_0, e5_0, e6_0, e7_0, e8_0, e0_1, e1_1, e2_1, e3_1, e4_1, e5_1, e6_1, e7_1, e8_1, e9_1, e10_1, e0_2, e1_2, e2_2, e3_2, e4_2, e5_2, e6_2, e7_2, e8_2, e9_2, e10_2, s2, s3, s5, s6, map_zero, mul_zero, sub_zero, add_zero] at h
  linear_combination h

end OMA.P134424

theorem OMA.solution : type_of% @OMA.S_oeis_a134424.main := by
  intro S G hS _ hG n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 10 := ⟨n - 10, by omega⟩
  have h := OMA.P134424.hrec S G hS hG N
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
