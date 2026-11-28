import OMAStatements.S_oeis_a171851
import Mathlib

namespace OMA.P171851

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

lemma dl1 : derivative ℚ (4 * X ^ 2 - 8 * X ^ 3 - 4 * X ^ 4 - 8 * X ^ 5 + 4 * X ^ 6 : PowerSeries ℚ) = 8 * X - 24 * X ^ 2 - 16 * X ^ 3 - 40 * X ^ 4 + 24 * X ^ 5 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl2 : derivative ℚ (4 - 10 * X + 4 * X ^ 2 - 6 * X ^ 3 + 4 * X ^ 4 - 2 * X ^ 5 : PowerSeries ℚ) = -10 + 8 * X - 18 * X ^ 2 + 16 * X ^ 3 - 10 * X ^ 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl3 : derivative ℚ (1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4 : PowerSeries ℚ) = -2 - 2 * X - 6 * X ^ 2 + 4 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl4 : derivative ℚ (-4 + 6 * X - 2 * X ^ 2 + 2 * X ^ 3 : PowerSeries ℚ) = 6 - 4 * X + 6 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl5 : derivative ℚ (-32 * X ^ 2 + 176 * X ^ 3 - 272 * X ^ 4 + 176 * X ^ 5 - 448 * X ^ 6 + 560 * X ^ 7 - 240 * X ^ 8 + 400 * X ^ 9 - 256 * X ^ 10 + 144 * X ^ 11 - 80 * X ^ 12 + 16 * X ^ 13 : PowerSeries ℚ) = -64 * X + 528 * X ^ 2 - 1088 * X ^ 3 + 880 * X ^ 4 - 2688 * X ^ 5 + 3920 * X ^ 6 - 1920 * X ^ 7 + 3600 * X ^ 8 - 2560 * X ^ 9 + 1584 * X ^ 10 - 960 * X ^ 11 + 208 * X ^ 12 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl6 : derivative ℚ (-64 * X + 336 * X ^ 2 - 400 * X ^ 3 + 144 * X ^ 4 - 1024 * X ^ 5 + 1040 * X ^ 6 - 400 * X ^ 7 + 720 * X ^ 8 - 704 * X ^ 9 + 272 * X ^ 10 - 80 * X ^ 11 + 16 * X ^ 12 : PowerSeries ℚ) = -64 + 672 * X - 1200 * X ^ 2 + 576 * X ^ 3 - 5120 * X ^ 4 + 6240 * X ^ 5 - 2800 * X ^ 6 + 5760 * X ^ 7 - 6336 * X ^ 8 + 2720 * X ^ 9 - 880 * X ^ 10 + 192 * X ^ 11 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl7 : derivative ℚ (-160 * X ^ 4 + 96 * X ^ 5 - 192 * X ^ 6 - 32 * X ^ 7 + 96 * X ^ 8 : PowerSeries ℚ) = -640 * X ^ 3 + 480 * X ^ 4 - 1152 * X ^ 5 - 224 * X ^ 6 + 768 * X ^ 7 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma hS' (S G : PowerSeries ℚ) (hS : S ^ 2 = (1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) (hG : 4 * X ^ 2 * ((1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) * G = (1 - X + X ^ 2 - S) ^ 2 * (1 - X ^ 2 - S)) : S ^ 2 = 1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4 := by
  linear_combination hS

lemma hG' (S G : PowerSeries ℚ) (hS : S ^ 2 = (1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) (hG : 4 * X ^ 2 * ((1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) * G = (1 - X + X ^ 2 - S) ^ 2 * (1 - X ^ 2 - S)) : (4 * X ^ 2 - 8 * X ^ 3 - 4 * X ^ 4 - 8 * X ^ 5 + 4 * X ^ 6) * G = (4 - 10 * X + 4 * X ^ 2 - 6 * X ^ 3 + 4 * X ^ 4 - 2 * X ^ 5) + (-4 + 6 * X - 2 * X ^ 2 + 2 * X ^ 3) * S := by
  linear_combination (1) * hG + (3 - S - 2 * X + X ^ 2) * hS

lemma hODE (S G : PowerSeries ℚ) (hS : S ^ 2 = (1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) (hG : 4 * X ^ 2 * ((1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) * G = (1 - X + X ^ 2 - S) ^ 2 * (1 - X ^ 2 - S)) : (-64 * X + 336 * X ^ 2 - 400 * X ^ 3 + 144 * X ^ 4 - 1024 * X ^ 5 + 1040 * X ^ 6 - 400 * X ^ 7 + 720 * X ^ 8 - 704 * X ^ 9 + 272 * X ^ 10 - 80 * X ^ 11 + 16 * X ^ 12) * G + (-32 * X ^ 2 + 176 * X ^ 3 - 272 * X ^ 4 + 176 * X ^ 5 - 448 * X ^ 6 + 560 * X ^ 7 - 240 * X ^ 8 + 400 * X ^ 9 - 256 * X ^ 10 + 144 * X ^ 11 - 80 * X ^ 12 + 16 * X ^ 13) * derivative ℚ G = -160 * X ^ 4 + 96 * X ^ 5 - 192 * X ^ 6 - 32 * X ^ 7 + 96 * X ^ 8 := by
  have h := ode S (1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4) (4 * X ^ 2 - 8 * X ^ 3 - 4 * X ^ 4 - 8 * X ^ 5 + 4 * X ^ 6) (4 - 10 * X + 4 * X ^ 2 - 6 * X ^ 3 + 4 * X ^ 4 - 2 * X ^ 5) (-4 + 6 * X - 2 * X ^ 2 + 2 * X ^ 3) G (hS' S G hS hG) (hG' S G hS hG)
  simp only [dl1, dl2, dl3, dl4] at h
  linear_combination h

lemma hu : (-32 + 48 * X - 16 * X ^ 2 + 16 * X ^ 3 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma hT (S G : PowerSeries ℚ) (hS : S ^ 2 = (1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) (hG : 4 * X ^ 2 * ((1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) * G = (1 - X + X ^ 2 - S) ^ 2 * (1 - X ^ 2 - S)) : (25668 - 104073 * X + 74306 * X ^ 2 + 12890 * X ^ 3 + 100740 * X ^ 4 - 82551 * X ^ 5 - 40104 * X ^ 6 + 63582 * X ^ 7 - 38066 * X ^ 8 + 9571 * X ^ 9) * G + (6306 * X - 22885 * X ^ 2 + 24576 * X ^ 3 - 5762 * X ^ 4 - 50314 * X ^ 5 + 30569 * X ^ 6 - 20028 * X ^ 7 + 67814 * X ^ 8 - 60530 * X ^ 9 + 14099 * X ^ 10) * derivative ℚ G + (-2176 * X ^ 2 + 10968 * X ^ 3 - 13408 * X ^ 4 + 4528 * X ^ 5 - 23936 * X ^ 6 + 24904 * X ^ 7 - 4352 * X ^ 8 + 13232 * X ^ 9 - 11232 * X ^ 10 + 2264 * X ^ 11) * derivative ℚ (derivative ℚ G) - (31530 * X ^ 3 - 7800 * X ^ 4 + 3090 * X ^ 5) = 0 := by
  have h0 := hODE S G hS hG
  have h1 := ode_d1 (-32 * X ^ 2 + 176 * X ^ 3 - 272 * X ^ 4 + 176 * X ^ 5 - 448 * X ^ 6 + 560 * X ^ 7 - 240 * X ^ 8 + 400 * X ^ 9 - 256 * X ^ 10 + 144 * X ^ 11 - 80 * X ^ 12 + 16 * X ^ 13) (-64 * X + 528 * X ^ 2 - 1088 * X ^ 3 + 880 * X ^ 4 - 2688 * X ^ 5 + 3920 * X ^ 6 - 1920 * X ^ 7 + 3600 * X ^ 8 - 2560 * X ^ 9 + 1584 * X ^ 10 - 960 * X ^ 11 + 208 * X ^ 12) (-64 * X + 336 * X ^ 2 - 400 * X ^ 3 + 144 * X ^ 4 - 1024 * X ^ 5 + 1040 * X ^ 6 - 400 * X ^ 7 + 720 * X ^ 8 - 704 * X ^ 9 + 272 * X ^ 10 - 80 * X ^ 11 + 16 * X ^ 12) (-64 + 672 * X - 1200 * X ^ 2 + 576 * X ^ 3 - 5120 * X ^ 4 + 6240 * X ^ 5 - 2800 * X ^ 6 + 5760 * X ^ 7 - 6336 * X ^ 8 + 2720 * X ^ 9 - 880 * X ^ 10 + 192 * X ^ 11) (-160 * X ^ 4 + 96 * X ^ 5 - 192 * X ^ 6 - 32 * X ^ 7 + 96 * X ^ 8) (-640 * X ^ 3 + 480 * X ^ 4 - 1152 * X ^ 5 - 224 * X ^ 6 + 768 * X ^ 7) G dl5 dl6 dl7 h0
  have hc : (X ^ 1 * (-32 + 48 * X - 16 * X ^ 2 + 16 * X ^ 3) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu
  have hm : (X ^ 1 * (-32 + 48 * X - 16 * X ^ 2 + 16 * X ^ 3)) * ((25668 - 104073 * X + 74306 * X ^ 2 + 12890 * X ^ 3 + 100740 * X ^ 4 - 82551 * X ^ 5 - 40104 * X ^ 6 + 63582 * X ^ 7 - 38066 * X ^ 8 + 9571 * X ^ 9) * G + (6306 * X - 22885 * X ^ 2 + 24576 * X ^ 3 - 5762 * X ^ 4 - 50314 * X ^ 5 + 30569 * X ^ 6 - 20028 * X ^ 7 + 67814 * X ^ 8 - 60530 * X ^ 9 + 14099 * X ^ 10) * derivative ℚ G + (-2176 * X ^ 2 + 10968 * X ^ 3 - 13408 * X ^ 4 + 4528 * X ^ 5 - 23936 * X ^ 6 + 24904 * X ^ 7 - 4352 * X ^ 8 + 13232 * X ^ 9 - 11232 * X ^ 10 + 2264 * X ^ 11) * derivative ℚ (derivative ℚ G) - (31530 * X ^ 3 - 7800 * X ^ 4 + 3090 * X ^ 5)) = 0 := by
    linear_combination (15010 - 17597 * X) * h0 + (-2176 * X + 2264 * X ^ 2) * h1
  exact (mul_eq_zero.mp hm).resolve_left hc

lemma hTC (S G : PowerSeries ℚ) (hS : S ^ 2 = (1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) (hG : 4 * X ^ 2 * ((1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) * G = (1 - X + X ^ 2 - S) ^ 2 * (1 - X ^ 2 - S)) : C (25668 : ℚ) * (X ^ 0 * (G)) + C (-104073 : ℚ) * (X ^ 1 * (G)) + C (74306 : ℚ) * (X ^ 2 * (G)) + C (12890 : ℚ) * (X ^ 3 * (G)) + C (100740 : ℚ) * (X ^ 4 * (G)) + C (-82551 : ℚ) * (X ^ 5 * (G)) + C (-40104 : ℚ) * (X ^ 6 * (G)) + C (63582 : ℚ) * (X ^ 7 * (G)) + C (-38066 : ℚ) * (X ^ 8 * (G)) + C (9571 : ℚ) * (X ^ 9 * (G)) + C (8482 : ℚ) * (X ^ 0 * (X * derivative ℚ G)) + C (-33853 : ℚ) * (X ^ 1 * (X * derivative ℚ G)) + C (37984 : ℚ) * (X ^ 2 * (X * derivative ℚ G)) + C (-10290 : ℚ) * (X ^ 3 * (X * derivative ℚ G)) + C (-26378 : ℚ) * (X ^ 4 * (X * derivative ℚ G)) + C (5665 : ℚ) * (X ^ 5 * (X * derivative ℚ G)) + C (-15676 : ℚ) * (X ^ 6 * (X * derivative ℚ G)) + C (54582 : ℚ) * (X ^ 7 * (X * derivative ℚ G)) + C (-49298 : ℚ) * (X ^ 8 * (X * derivative ℚ G)) + C (11835 : ℚ) * (X ^ 9 * (X * derivative ℚ G)) + C (-2176 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) + C (10968 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) + C (-13408 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) + C (4528 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ G))) + C (-23936 : ℚ) * (X ^ 4 * (X * derivative ℚ (X * derivative ℚ G))) + C (24904 : ℚ) * (X ^ 5 * (X * derivative ℚ (X * derivative ℚ G))) + C (-4352 : ℚ) * (X ^ 6 * (X * derivative ℚ (X * derivative ℚ G))) + C (13232 : ℚ) * (X ^ 7 * (X * derivative ℚ (X * derivative ℚ G))) + C (-11232 : ℚ) * (X ^ 8 * (X * derivative ℚ (X * derivative ℚ G))) + C (2264 : ℚ) * (X ^ 9 * (X * derivative ℚ (X * derivative ℚ G))) - (C (31530 : ℚ) * X ^ 3 + C (-7800 : ℚ) * X ^ 4 + C (3090 : ℚ) * X ^ 5) = 0 := by
  have h := hT S G hS hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h + (-2176 + 10968 * X - 13408 * X ^ 2 + 4528 * X ^ 3 - 23936 * X ^ 4 + 24904 * X ^ 5 - 4352 * X ^ 6 + 13232 * X ^ 7 - 11232 * X ^ 8 + 2264 * X ^ 9) * theta2 G

lemma hrec (S G : PowerSeries ℚ) (hS : S ^ 2 = (1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) (hG : 4 * X ^ 2 * ((1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) * G = (1 - X + X ^ 2 - S) ^ 2 * (1 - X ^ 2 - S)) (N : ℕ) : ((25668) * ((N : ℚ) + 9) ^ 0 + (8482) * ((N : ℚ) + 9) ^ 1 + (-2176) * ((N : ℚ) + 9) ^ 2) * coeff (N + 9) G + ((-59252) * ((N : ℚ) + 9) ^ 0 + (-55789) * ((N : ℚ) + 9) ^ 1 + (10968) * ((N : ℚ) + 9) ^ 2) * coeff (N + 8) G + ((-55294) * ((N : ℚ) + 9) ^ 0 + (91616) * ((N : ℚ) + 9) ^ 1 + (-13408) * ((N : ℚ) + 9) ^ 2) * coeff (N + 7) G + ((84512) * ((N : ℚ) + 9) ^ 0 + (-37458) * ((N : ℚ) + 9) ^ 1 + (4528) * ((N : ℚ) + 9) ^ 2) * coeff (N + 6) G + ((-176724) * ((N : ℚ) + 9) ^ 0 + (165110) * ((N : ℚ) + 9) ^ 1 + (-23936) * ((N : ℚ) + 9) ^ 2) * coeff (N + 5) G + ((511724) * ((N : ℚ) + 9) ^ 0 + (-243375) * ((N : ℚ) + 9) ^ 1 + (24904) * ((N : ℚ) + 9) ^ 2) * coeff (N + 4) G + ((-102720) * ((N : ℚ) + 9) ^ 0 + (36548) * ((N : ℚ) + 9) ^ 1 + (-4352) * ((N : ℚ) + 9) ^ 2) * coeff (N + 3) G + ((329876) * ((N : ℚ) + 9) ^ 0 + (-130666) * ((N : ℚ) + 9) ^ 1 + (13232) * ((N : ℚ) + 9) ^ 2) * coeff (N + 2) G + ((-362530) * ((N : ℚ) + 9) ^ 0 + (130414) * ((N : ℚ) + 9) ^ 1 + (-11232) * ((N : ℚ) + 9) ^ 2) * coeff (N + 1) G + ((86440) * ((N : ℚ) + 9) ^ 0 + (-28917) * ((N : ℚ) + 9) ^ 1 + (2264) * ((N : ℚ) + 9) ^ 2) * coeff (N + 0) G = 0 := by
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
  have e0_2 : coeff (N + 9) (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 9) ^ 2 * coeff (N + 9) G := by
    rw [show N + 9 = N + 9 + 0 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e1_2 : coeff (N + 9) (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 8) ^ 2 * coeff (N + 8) G := by
    rw [show N + 9 = N + 8 + 1 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e2_2 : coeff (N + 9) (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 7) ^ 2 * coeff (N + 7) G := by
    rw [show N + 9 = N + 7 + 2 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e3_2 : coeff (N + 9) (X ^ 3 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 6) ^ 2 * coeff (N + 6) G := by
    rw [show N + 9 = N + 6 + 3 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e4_2 : coeff (N + 9) (X ^ 4 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 5) ^ 2 * coeff (N + 5) G := by
    rw [show N + 9 = N + 5 + 4 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e5_2 : coeff (N + 9) (X ^ 5 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 4) ^ 2 * coeff (N + 4) G := by
    rw [show N + 9 = N + 4 + 5 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e6_2 : coeff (N + 9) (X ^ 6 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 3) ^ 2 * coeff (N + 3) G := by
    rw [show N + 9 = N + 3 + 6 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e7_2 : coeff (N + 9) (X ^ 7 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 2) ^ 2 * coeff (N + 2) G := by
    rw [show N + 9 = N + 2 + 7 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e8_2 : coeff (N + 9) (X ^ 8 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 1) ^ 2 * coeff (N + 1) G := by
    rw [show N + 9 = N + 1 + 8 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e9_2 : coeff (N + 9) (X ^ 9 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 0) ^ 2 * coeff (N + 0) G := by
    rw [show N + 9 = N + 0 + 9 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have s3 : coeff (N + 9) (X ^ 3 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s4 : coeff (N + 9) (X ^ 4 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s5 : coeff (N + 9) (X ^ 5 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [map_add, map_sub, coeff_C_mul, e0_0, e1_0, e2_0, e3_0, e4_0, e5_0, e6_0, e7_0, e8_0, e9_0, e0_1, e1_1, e2_1, e3_1, e4_1, e5_1, e6_1, e7_1, e8_1, e9_1, e0_2, e1_2, e2_2, e3_2, e4_2, e5_2, e6_2, e7_2, e8_2, e9_2, s3, s4, s5, map_zero, mul_zero, sub_zero, add_zero] at h
  linear_combination h

end OMA.P171851

theorem OMA.solution : type_of% @OMA.S_oeis_a171851.main := by
  intro S G hS _ hG n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 9 := ⟨n - 9, by omega⟩
  have h := OMA.P171851.hrec S G hS hG N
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
