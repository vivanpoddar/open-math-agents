import OMAStatements.S_oeis_a171854
import Mathlib

namespace OMA.P171854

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

lemma dl1 : derivative ℚ (-64 * X ^ 6 + 128 * X ^ 7 + 64 * X ^ 8 + 128 * X ^ 9 - 64 * X ^ 10 : PowerSeries ℚ) = -384 * X ^ 5 + 896 * X ^ 6 + 512 * X ^ 7 + 1152 * X ^ 8 - 640 * X ^ 9 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl2 : derivative ℚ (32 * X ^ 4 - 96 * X ^ 5 + 64 * X ^ 7 + 64 * X ^ 8 - 96 * X ^ 10 + 32 * X ^ 11 : PowerSeries ℚ) = 128 * X ^ 3 - 480 * X ^ 4 + 448 * X ^ 6 + 512 * X ^ 7 - 960 * X ^ 9 + 352 * X ^ 10 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl3 : derivative ℚ (1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4 : PowerSeries ℚ) = -2 - 2 * X - 6 * X ^ 2 + 4 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl4 : derivative ℚ (-32 * X ^ 4 + 64 * X ^ 5 + 32 * X ^ 6 - 32 * X ^ 7 - 32 * X ^ 9 : PowerSeries ℚ) = -128 * X ^ 3 + 320 * X ^ 4 + 192 * X ^ 5 - 224 * X ^ 6 - 288 * X ^ 8 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl5 : derivative ℚ (4096 * X ^ 10 - 24576 * X ^ 11 + 36864 * X ^ 12 + 4096 * X ^ 13 + 20480 * X ^ 14 - 77824 * X ^ 15 - 53248 * X ^ 16 + 20480 * X ^ 17 + 28672 * X ^ 18 + 61440 * X ^ 19 - 20480 * X ^ 20 + 12288 * X ^ 21 - 16384 * X ^ 22 + 4096 * X ^ 23 : PowerSeries ℚ) = 40960 * X ^ 9 - 270336 * X ^ 10 + 442368 * X ^ 11 + 53248 * X ^ 12 + 286720 * X ^ 13 - 1167360 * X ^ 14 - 851968 * X ^ 15 + 348160 * X ^ 16 + 516096 * X ^ 17 + 1167360 * X ^ 18 - 409600 * X ^ 19 + 258048 * X ^ 20 - 360448 * X ^ 21 + 94208 * X ^ 22 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl6 : derivative ℚ (8192 * X ^ 9 - 45056 * X ^ 10 + 61440 * X ^ 11 - 24576 * X ^ 12 + 143360 * X ^ 13 - 196608 * X ^ 14 + 28672 * X ^ 15 - 122880 * X ^ 16 + 94208 * X ^ 17 - 81920 * X ^ 18 - 20480 * X ^ 19 - 8192 * X ^ 20 + 20480 * X ^ 21 - 4096 * X ^ 22 : PowerSeries ℚ) = 73728 * X ^ 8 - 450560 * X ^ 9 + 675840 * X ^ 10 - 294912 * X ^ 11 + 1863680 * X ^ 12 - 2752512 * X ^ 13 + 430080 * X ^ 14 - 1966080 * X ^ 15 + 1601536 * X ^ 16 - 1474560 * X ^ 17 - 389120 * X ^ 18 - 163840 * X ^ 19 + 430080 * X ^ 20 - 90112 * X ^ 21 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl7 : derivative ℚ (20480 * X ^ 12 - 45056 * X ^ 13 - 57344 * X ^ 14 + 61440 * X ^ 15 + 86016 * X ^ 16 + 16384 * X ^ 17 - 86016 * X ^ 18 - 36864 * X ^ 19 + 40960 * X ^ 20 + 4096 * X ^ 21 - 4096 * X ^ 22 : PowerSeries ℚ) = 245760 * X ^ 11 - 585728 * X ^ 12 - 802816 * X ^ 13 + 921600 * X ^ 14 + 1376256 * X ^ 15 + 278528 * X ^ 16 - 1548288 * X ^ 17 - 700416 * X ^ 18 + 819200 * X ^ 19 + 86016 * X ^ 20 - 90112 * X ^ 21 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma hS' (S G : PowerSeries ℚ) (hS : S ^ 2 = (1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) (hG : (8 * X ^ 4 - 2 * X ^ 2 * (1 - X + X ^ 2 - S) ^ 2) * G = (1 - X ^ 2) * (1 - X + X ^ 2 - S) ^ 2 * (1 - X - X ^ 2 - S)) : S ^ 2 = 1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4 := by
  linear_combination hS

lemma hG' (S G : PowerSeries ℚ) (hS : S ^ 2 = (1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) (hG : (8 * X ^ 4 - 2 * X ^ 2 * (1 - X + X ^ 2 - S) ^ 2) * G = (1 - X ^ 2) * (1 - X + X ^ 2 - S) ^ 2 * (1 - X - X ^ 2 - S)) : (-64 * X ^ 6 + 128 * X ^ 7 + 64 * X ^ 8 + 128 * X ^ 9 - 64 * X ^ 10) * G = (32 * X ^ 4 - 96 * X ^ 5 + 64 * X ^ 7 + 64 * X ^ 8 - 96 * X ^ 10 + 32 * X ^ 11) + (-32 * X ^ 4 + 64 * X ^ 5 + 32 * X ^ 6 - 32 * X ^ 7 - 32 * X ^ 9) * S := by
  linear_combination (-4 * X ^ 2 - 4 * X ^ 2 * S + 8 * X ^ 3 + 4 * X ^ 3 * S + 4 * X ^ 4 - 4 * X ^ 4 * S + 8 * X ^ 5 - 4 * X ^ 6) * hG + (4 * X ^ 2 - 8 * X ^ 2 * S + 4 * X ^ 2 * S ^ 2 - 12 * X ^ 3 + 16 * X ^ 3 * S - 4 * X ^ 3 * S ^ 2 + 44 * X ^ 4 + 8 * X ^ 4 * G - 24 * X ^ 4 * S - 8 * X ^ 4 * S * G - 32 * X ^ 5 - 16 * X ^ 5 * G - 8 * X ^ 5 * S + 8 * X ^ 5 * S * G + 4 * X ^ 5 * S ^ 2 - 48 * X ^ 6 + 56 * X ^ 6 * G + 32 * X ^ 6 * S - 8 * X ^ 6 * S * G - 4 * X ^ 6 * S ^ 2 + 48 * X ^ 7 - 16 * X ^ 7 * G - 8 * X ^ 7 * S - 4 * X ^ 8 + 8 * X ^ 8 * G - 4 * X ^ 9 + 4 * X ^ 10) * hS

lemma hODE (S G : PowerSeries ℚ) (hS : S ^ 2 = (1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) (hG : (8 * X ^ 4 - 2 * X ^ 2 * (1 - X + X ^ 2 - S) ^ 2) * G = (1 - X ^ 2) * (1 - X + X ^ 2 - S) ^ 2 * (1 - X - X ^ 2 - S)) : (8192 * X ^ 9 - 45056 * X ^ 10 + 61440 * X ^ 11 - 24576 * X ^ 12 + 143360 * X ^ 13 - 196608 * X ^ 14 + 28672 * X ^ 15 - 122880 * X ^ 16 + 94208 * X ^ 17 - 81920 * X ^ 18 - 20480 * X ^ 19 - 8192 * X ^ 20 + 20480 * X ^ 21 - 4096 * X ^ 22) * G + (4096 * X ^ 10 - 24576 * X ^ 11 + 36864 * X ^ 12 + 4096 * X ^ 13 + 20480 * X ^ 14 - 77824 * X ^ 15 - 53248 * X ^ 16 + 20480 * X ^ 17 + 28672 * X ^ 18 + 61440 * X ^ 19 - 20480 * X ^ 20 + 12288 * X ^ 21 - 16384 * X ^ 22 + 4096 * X ^ 23) * derivative ℚ G = 20480 * X ^ 12 - 45056 * X ^ 13 - 57344 * X ^ 14 + 61440 * X ^ 15 + 86016 * X ^ 16 + 16384 * X ^ 17 - 86016 * X ^ 18 - 36864 * X ^ 19 + 40960 * X ^ 20 + 4096 * X ^ 21 - 4096 * X ^ 22 := by
  have h := ode S (1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4) (-64 * X ^ 6 + 128 * X ^ 7 + 64 * X ^ 8 + 128 * X ^ 9 - 64 * X ^ 10) (32 * X ^ 4 - 96 * X ^ 5 + 64 * X ^ 7 + 64 * X ^ 8 - 96 * X ^ 10 + 32 * X ^ 11) (-32 * X ^ 4 + 64 * X ^ 5 + 32 * X ^ 6 - 32 * X ^ 7 - 32 * X ^ 9) G (hS' S G hS hG) (hG' S G hS hG)
  simp only [dl1, dl2, dl3, dl4] at h
  linear_combination h

lemma hu : (4096 - 24576 * X + 36864 * X ^ 2 + 4096 * X ^ 3 + 20480 * X ^ 4 - 77824 * X ^ 5 - 53248 * X ^ 6 + 20480 * X ^ 7 + 28672 * X ^ 8 + 61440 * X ^ 9 - 20480 * X ^ 10 + 12288 * X ^ 11 - 16384 * X ^ 12 + 4096 * X ^ 13 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma hT (S G : PowerSeries ℚ) (hS : S ^ 2 = (1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) (hG : (8 * X ^ 4 - 2 * X ^ 2 * (1 - X + X ^ 2 - S) ^ 2) * G = (1 - X ^ 2) * (1 - X + X ^ 2 - S) ^ 2 * (1 - X - X ^ 2 - S)) : (17858 - 40765 * X - 14229 * X ^ 2 - 14053 * X ^ 3 + 30347 * X ^ 4 + 6109 * X ^ 5 - 7275 * X ^ 6) * G + (4759 * X - 10890 * X ^ 2 - 5810 * X ^ 3 + 13574 * X ^ 4 - 10074 * X ^ 5 + 1166 * X ^ 6 + 7275 * X ^ 7) * derivative ℚ G + (-1390 * X ^ 2 + 4884 * X ^ 3 + 60 * X ^ 4 - 5080 * X ^ 5 - 8476 * X ^ 6 - 3652 * X ^ 7 + 2878 * X ^ 8) * derivative ℚ (derivative ℚ G) - (23795 * X ^ 3 + 16511 * X ^ 4 - 11479 * X ^ 5 - 7275 * X ^ 6) = 0 := by
  have h0 := hODE S G hS hG
  have h1 := ode_d1 (4096 * X ^ 10 - 24576 * X ^ 11 + 36864 * X ^ 12 + 4096 * X ^ 13 + 20480 * X ^ 14 - 77824 * X ^ 15 - 53248 * X ^ 16 + 20480 * X ^ 17 + 28672 * X ^ 18 + 61440 * X ^ 19 - 20480 * X ^ 20 + 12288 * X ^ 21 - 16384 * X ^ 22 + 4096 * X ^ 23) (40960 * X ^ 9 - 270336 * X ^ 10 + 442368 * X ^ 11 + 53248 * X ^ 12 + 286720 * X ^ 13 - 1167360 * X ^ 14 - 851968 * X ^ 15 + 348160 * X ^ 16 + 516096 * X ^ 17 + 1167360 * X ^ 18 - 409600 * X ^ 19 + 258048 * X ^ 20 - 360448 * X ^ 21 + 94208 * X ^ 22) (8192 * X ^ 9 - 45056 * X ^ 10 + 61440 * X ^ 11 - 24576 * X ^ 12 + 143360 * X ^ 13 - 196608 * X ^ 14 + 28672 * X ^ 15 - 122880 * X ^ 16 + 94208 * X ^ 17 - 81920 * X ^ 18 - 20480 * X ^ 19 - 8192 * X ^ 20 + 20480 * X ^ 21 - 4096 * X ^ 22) (73728 * X ^ 8 - 450560 * X ^ 9 + 675840 * X ^ 10 - 294912 * X ^ 11 + 1863680 * X ^ 12 - 2752512 * X ^ 13 + 430080 * X ^ 14 - 1966080 * X ^ 15 + 1601536 * X ^ 16 - 1474560 * X ^ 17 - 389120 * X ^ 18 - 163840 * X ^ 19 + 430080 * X ^ 20 - 90112 * X ^ 21) (20480 * X ^ 12 - 45056 * X ^ 13 - 57344 * X ^ 14 + 61440 * X ^ 15 + 86016 * X ^ 16 + 16384 * X ^ 17 - 86016 * X ^ 18 - 36864 * X ^ 19 + 40960 * X ^ 20 + 4096 * X ^ 21 - 4096 * X ^ 22) (245760 * X ^ 11 - 585728 * X ^ 12 - 802816 * X ^ 13 + 921600 * X ^ 14 + 1376256 * X ^ 15 + 278528 * X ^ 16 - 1548288 * X ^ 17 - 700416 * X ^ 18 + 819200 * X ^ 19 + 86016 * X ^ 20 - 90112 * X ^ 21) G dl5 dl6 dl7 h0
  have hc : (X ^ 9 * (4096 - 24576 * X + 36864 * X ^ 2 + 4096 * X ^ 3 + 20480 * X ^ 4 - 77824 * X ^ 5 - 53248 * X ^ 6 + 20480 * X ^ 7 + 28672 * X ^ 8 + 61440 * X ^ 9 - 20480 * X ^ 10 + 12288 * X ^ 11 - 16384 * X ^ 12 + 4096 * X ^ 13) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu
  have hm : (X ^ 9 * (4096 - 24576 * X + 36864 * X ^ 2 + 4096 * X ^ 3 + 20480 * X ^ 4 - 77824 * X ^ 5 - 53248 * X ^ 6 + 20480 * X ^ 7 + 28672 * X ^ 8 + 61440 * X ^ 9 - 20480 * X ^ 10 + 12288 * X ^ 11 - 16384 * X ^ 12 + 4096 * X ^ 13)) * ((17858 - 40765 * X - 14229 * X ^ 2 - 14053 * X ^ 3 + 30347 * X ^ 4 + 6109 * X ^ 5 - 7275 * X ^ 6) * G + (4759 * X - 10890 * X ^ 2 - 5810 * X ^ 3 + 13574 * X ^ 4 - 10074 * X ^ 5 + 1166 * X ^ 6 + 7275 * X ^ 7) * derivative ℚ G + (-1390 * X ^ 2 + 4884 * X ^ 3 + 60 * X ^ 4 - 5080 * X ^ 5 - 8476 * X ^ 6 - 3652 * X ^ 7 + 2878 * X ^ 8) * derivative ℚ (derivative ℚ G) - (23795 * X ^ 3 + 16511 * X ^ 4 - 11479 * X ^ 5 - 7275 * X ^ 6)) = 0 := by
    linear_combination (21439 - 76448 * X - 2960 * X ^ 2 + 78594 * X ^ 3 + 151488 * X ^ 4 + 67120 * X ^ 5 - 56041 * X ^ 6) * h0 + (-1390 * X + 4884 * X ^ 2 + 60 * X ^ 3 - 5080 * X ^ 4 - 8476 * X ^ 5 - 3652 * X ^ 6 + 2878 * X ^ 7) * h1
  exact (mul_eq_zero.mp hm).resolve_left hc

lemma hTC (S G : PowerSeries ℚ) (hS : S ^ 2 = (1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) (hG : (8 * X ^ 4 - 2 * X ^ 2 * (1 - X + X ^ 2 - S) ^ 2) * G = (1 - X ^ 2) * (1 - X + X ^ 2 - S) ^ 2 * (1 - X - X ^ 2 - S)) : C (17858 : ℚ) * (X ^ 0 * (G)) + C (-40765 : ℚ) * (X ^ 1 * (G)) + C (-14229 : ℚ) * (X ^ 2 * (G)) + C (-14053 : ℚ) * (X ^ 3 * (G)) + C (30347 : ℚ) * (X ^ 4 * (G)) + C (6109 : ℚ) * (X ^ 5 * (G)) + C (-7275 : ℚ) * (X ^ 6 * (G)) + C (6149 : ℚ) * (X ^ 0 * (X * derivative ℚ G)) + C (-15774 : ℚ) * (X ^ 1 * (X * derivative ℚ G)) + C (-5870 : ℚ) * (X ^ 2 * (X * derivative ℚ G)) + C (18654 : ℚ) * (X ^ 3 * (X * derivative ℚ G)) + C (-1598 : ℚ) * (X ^ 4 * (X * derivative ℚ G)) + C (4818 : ℚ) * (X ^ 5 * (X * derivative ℚ G)) + C (4397 : ℚ) * (X ^ 6 * (X * derivative ℚ G)) + C (-1390 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) + C (4884 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) + C (60 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) + C (-5080 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ G))) + C (-8476 : ℚ) * (X ^ 4 * (X * derivative ℚ (X * derivative ℚ G))) + C (-3652 : ℚ) * (X ^ 5 * (X * derivative ℚ (X * derivative ℚ G))) + C (2878 : ℚ) * (X ^ 6 * (X * derivative ℚ (X * derivative ℚ G))) - (C (23795 : ℚ) * X ^ 3 + C (16511 : ℚ) * X ^ 4 + C (-11479 : ℚ) * X ^ 5 + C (-7275 : ℚ) * X ^ 6) = 0 := by
  have h := hT S G hS hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h + (-1390 + 4884 * X + 60 * X ^ 2 - 5080 * X ^ 3 - 8476 * X ^ 4 - 3652 * X ^ 5 + 2878 * X ^ 6) * theta2 G

lemma hrec (S G : PowerSeries ℚ) (hS : S ^ 2 = (1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) (hG : (8 * X ^ 4 - 2 * X ^ 2 * (1 - X + X ^ 2 - S) ^ 2) * G = (1 - X ^ 2) * (1 - X + X ^ 2 - S) ^ 2 * (1 - X - X ^ 2 - S)) (N : ℕ) : ((17858) * ((N : ℚ) + 7) ^ 0 + (6149) * ((N : ℚ) + 7) ^ 1 + (-1390) * ((N : ℚ) + 7) ^ 2) * coeff (N + 7) G + ((-20107) * ((N : ℚ) + 7) ^ 0 + (-25542) * ((N : ℚ) + 7) ^ 1 + (4884) * ((N : ℚ) + 7) ^ 2) * coeff (N + 6) G + ((-2249) * ((N : ℚ) + 7) ^ 0 + (-6110) * ((N : ℚ) + 7) ^ 1 + (60) * ((N : ℚ) + 7) ^ 2) * coeff (N + 5) G + ((-115735) * ((N : ℚ) + 7) ^ 0 + (49134) * ((N : ℚ) + 7) ^ 1 + (-5080) * ((N : ℚ) + 7) ^ 2) * coeff (N + 4) G + ((-98877) * ((N : ℚ) + 7) ^ 0 + (66210) * ((N : ℚ) + 7) ^ 1 + (-8476) * ((N : ℚ) + 7) ^ 2) * coeff (N + 3) G + ((-109281) * ((N : ℚ) + 7) ^ 0 + (41338) * ((N : ℚ) + 7) ^ 1 + (-3652) * ((N : ℚ) + 7) ^ 2) * coeff (N + 2) G + ((69951) * ((N : ℚ) + 7) ^ 0 + (-30139) * ((N : ℚ) + 7) ^ 1 + (2878) * ((N : ℚ) + 7) ^ 2) * coeff (N + 1) G = 0 := by
  have h := congrArg (coeff (N + 7)) (hTC S G hS hG)
  have e0_0 : coeff (N + 7) (X ^ 0 * (G)) = ((N : ℚ) + 7) ^ 0 * coeff (N + 7) G := by
    rw [show N + 7 = N + 7 + 0 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e1_0 : coeff (N + 7) (X ^ 1 * (G)) = ((N : ℚ) + 6) ^ 0 * coeff (N + 6) G := by
    rw [show N + 7 = N + 6 + 1 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e2_0 : coeff (N + 7) (X ^ 2 * (G)) = ((N : ℚ) + 5) ^ 0 * coeff (N + 5) G := by
    rw [show N + 7 = N + 5 + 2 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e3_0 : coeff (N + 7) (X ^ 3 * (G)) = ((N : ℚ) + 4) ^ 0 * coeff (N + 4) G := by
    rw [show N + 7 = N + 4 + 3 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e4_0 : coeff (N + 7) (X ^ 4 * (G)) = ((N : ℚ) + 3) ^ 0 * coeff (N + 3) G := by
    rw [show N + 7 = N + 3 + 4 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e5_0 : coeff (N + 7) (X ^ 5 * (G)) = ((N : ℚ) + 2) ^ 0 * coeff (N + 2) G := by
    rw [show N + 7 = N + 2 + 5 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e6_0 : coeff (N + 7) (X ^ 6 * (G)) = ((N : ℚ) + 1) ^ 0 * coeff (N + 1) G := by
    rw [show N + 7 = N + 1 + 6 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e0_1 : coeff (N + 7) (X ^ 0 * (X * derivative ℚ G)) = ((N : ℚ) + 7) ^ 1 * coeff (N + 7) G := by
    rw [show N + 7 = N + 7 + 0 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e1_1 : coeff (N + 7) (X ^ 1 * (X * derivative ℚ G)) = ((N : ℚ) + 6) ^ 1 * coeff (N + 6) G := by
    rw [show N + 7 = N + 6 + 1 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e2_1 : coeff (N + 7) (X ^ 2 * (X * derivative ℚ G)) = ((N : ℚ) + 5) ^ 1 * coeff (N + 5) G := by
    rw [show N + 7 = N + 5 + 2 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e3_1 : coeff (N + 7) (X ^ 3 * (X * derivative ℚ G)) = ((N : ℚ) + 4) ^ 1 * coeff (N + 4) G := by
    rw [show N + 7 = N + 4 + 3 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e4_1 : coeff (N + 7) (X ^ 4 * (X * derivative ℚ G)) = ((N : ℚ) + 3) ^ 1 * coeff (N + 3) G := by
    rw [show N + 7 = N + 3 + 4 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e5_1 : coeff (N + 7) (X ^ 5 * (X * derivative ℚ G)) = ((N : ℚ) + 2) ^ 1 * coeff (N + 2) G := by
    rw [show N + 7 = N + 2 + 5 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e6_1 : coeff (N + 7) (X ^ 6 * (X * derivative ℚ G)) = ((N : ℚ) + 1) ^ 1 * coeff (N + 1) G := by
    rw [show N + 7 = N + 1 + 6 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e0_2 : coeff (N + 7) (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 7) ^ 2 * coeff (N + 7) G := by
    rw [show N + 7 = N + 7 + 0 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e1_2 : coeff (N + 7) (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 6) ^ 2 * coeff (N + 6) G := by
    rw [show N + 7 = N + 6 + 1 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e2_2 : coeff (N + 7) (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 5) ^ 2 * coeff (N + 5) G := by
    rw [show N + 7 = N + 5 + 2 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e3_2 : coeff (N + 7) (X ^ 3 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 4) ^ 2 * coeff (N + 4) G := by
    rw [show N + 7 = N + 4 + 3 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e4_2 : coeff (N + 7) (X ^ 4 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 3) ^ 2 * coeff (N + 3) G := by
    rw [show N + 7 = N + 3 + 4 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e5_2 : coeff (N + 7) (X ^ 5 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 2) ^ 2 * coeff (N + 2) G := by
    rw [show N + 7 = N + 2 + 5 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e6_2 : coeff (N + 7) (X ^ 6 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 1) ^ 2 * coeff (N + 1) G := by
    rw [show N + 7 = N + 1 + 6 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have s3 : coeff (N + 7) (X ^ 3 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s4 : coeff (N + 7) (X ^ 4 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s5 : coeff (N + 7) (X ^ 5 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s6 : coeff (N + 7) (X ^ 6 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [map_add, map_sub, coeff_C_mul, e0_0, e1_0, e2_0, e3_0, e4_0, e5_0, e6_0, e0_1, e1_1, e2_1, e3_1, e4_1, e5_1, e6_1, e0_2, e1_2, e2_2, e3_2, e4_2, e5_2, e6_2, s3, s4, s5, s6, map_zero, mul_zero, sub_zero, add_zero] at h
  linear_combination h

end OMA.P171854

theorem OMA.solution : type_of% @OMA.S_oeis_a171854.main := by
  intro S G hS _ hG n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 7 := ⟨n - 7, by omega⟩
  have h := OMA.P171854.hrec S G hS hG N
  have t1 : N + 7 - 1 = N + 6 := by omega
  have t2 : N + 7 - 2 = N + 5 := by omega
  have t3 : N + 7 - 3 = N + 4 := by omega
  have t4 : N + 7 - 4 = N + 3 := by omega
  have t5 : N + 7 - 5 = N + 2 := by omega
  have t6 : N + 7 - 6 = N + 1 := by omega
  simp only [t1, t2, t3, t4, t5, t6]
  push_cast
  linear_combination h
