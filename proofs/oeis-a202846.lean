import OMAStatements.S_oeis_a202846
import Mathlib

namespace OMA.P202846

open PowerSeries

set_option maxHeartbeats 1600000 in
lemma dOfNat (m : ℕ) [m.AtLeastTwo] : derivative ℚ (ofNat(m) : PowerSeries ℚ) = 0 := by
  rw [← Nat.cast_ofNat (R := PowerSeries ℚ)]
  exact Derivation.map_natCast _ _

set_option maxHeartbeats 1600000 in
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

set_option maxHeartbeats 1600000 in
lemma ode_d1 (a a' b b' c c' G : PowerSeries ℚ) (ha : derivative ℚ a = a') (hb : derivative ℚ b = b')
    (hc : derivative ℚ c = c') (h : b * G + a * derivative ℚ G = c) :
    b' * G + (a' + b) * derivative ℚ G + a * derivative ℚ (derivative ℚ G) = c' := by
  have h' := congrArg (derivative ℚ) h
  simp only [map_add, Derivation.leibniz, smul_eq_mul] at h'
  rw [ha, hb, hc] at h'
  linear_combination h'

set_option maxHeartbeats 1600000 in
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

set_option maxHeartbeats 1600000 in
lemma coeff_theta (F : PowerSeries ℚ) (k : ℕ) : coeff k (X * derivative ℚ F) = (k : ℚ) * coeff k F := by
  rcases k with _ | k
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

set_option maxHeartbeats 1600000 in
lemma theta2 (G : PowerSeries ℚ) : X * derivative ℚ (X * derivative ℚ G)
    = X * derivative ℚ G + X ^ 2 * derivative ℚ (derivative ℚ G) := by
  rw [Derivation.leibniz, derivative_X]
  simp only [smul_eq_mul]
  ring

set_option maxHeartbeats 1600000 in
lemma theta3 (G : PowerSeries ℚ) : X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G))
    = X * derivative ℚ G + 3 * X ^ 2 * derivative ℚ (derivative ℚ G)
      + X ^ 3 * derivative ℚ (derivative ℚ (derivative ℚ G)) := by
  rw [theta2]
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul, nsmul_eq_mul,
    Derivation.map_one_eq_zero, mul_zero, add_zero]
  push_cast
  ring

set_option maxHeartbeats 1600000 in
lemma dl1 : derivative ℚ (4 * X ^ 2 - 8 * X ^ 3 - 16 * X ^ 5 - 8 * X ^ 7 + 4 * X ^ 8 : PowerSeries ℚ) = 8 * X - 24 * X ^ 2 - 80 * X ^ 4 - 56 * X ^ 6 + 32 * X ^ 7 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl2 : derivative ℚ (-2 + 6 * X - 4 * X ^ 3 - 4 * X ^ 4 + 6 * X ^ 6 - 2 * X ^ 7 : PowerSeries ℚ) = 6 - 12 * X ^ 2 - 16 * X ^ 3 + 36 * X ^ 5 - 14 * X ^ 6 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl3 : derivative ℚ (1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4 : PowerSeries ℚ) = -2 - 2 * X - 6 * X ^ 2 + 4 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl4 : derivative ℚ (2 - 4 * X - 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 5 : PowerSeries ℚ) = -4 - 4 * X + 6 * X ^ 2 + 10 * X ^ 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl5 : derivative ℚ (16 * X ^ 2 - 96 * X ^ 3 + 160 * X ^ 4 - 80 * X ^ 5 + 224 * X ^ 6 - 288 * X ^ 7 - 128 * X ^ 8 - 224 * X ^ 9 - 96 * X ^ 10 + 320 * X ^ 11 + 32 * X ^ 12 + 288 * X ^ 13 - 144 * X ^ 14 + 64 * X ^ 15 - 64 * X ^ 16 + 16 * X ^ 17 : PowerSeries ℚ) = 32 * X - 288 * X ^ 2 + 640 * X ^ 3 - 400 * X ^ 4 + 1344 * X ^ 5 - 2016 * X ^ 6 - 1024 * X ^ 7 - 2016 * X ^ 8 - 960 * X ^ 9 + 3520 * X ^ 10 + 384 * X ^ 11 + 3744 * X ^ 12 - 2016 * X ^ 13 + 960 * X ^ 14 - 1024 * X ^ 15 + 272 * X ^ 16 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl6 : derivative ℚ (32 * X - 176 * X ^ 2 + 304 * X ^ 3 - 464 * X ^ 4 + 1088 * X ^ 5 - 832 * X ^ 6 + 832 * X ^ 7 - 1856 * X ^ 8 + 64 * X ^ 9 - 640 * X ^ 10 + 512 * X ^ 11 + 128 * X ^ 12 - 160 * X ^ 13 + 48 * X ^ 14 - 48 * X ^ 15 + 16 * X ^ 16 : PowerSeries ℚ) = 32 - 352 * X + 912 * X ^ 2 - 1856 * X ^ 3 + 5440 * X ^ 4 - 4992 * X ^ 5 + 5824 * X ^ 6 - 14848 * X ^ 7 + 576 * X ^ 8 - 6400 * X ^ 9 + 5632 * X ^ 10 + 1536 * X ^ 11 - 2080 * X ^ 12 + 672 * X ^ 13 - 720 * X ^ 14 + 256 * X ^ 15 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl7 : derivative ℚ (80 * X ^ 4 - 176 * X ^ 5 - 224 * X ^ 6 + 240 * X ^ 7 + 336 * X ^ 8 + 64 * X ^ 9 - 336 * X ^ 10 - 144 * X ^ 11 + 160 * X ^ 12 + 16 * X ^ 13 - 16 * X ^ 14 : PowerSeries ℚ) = 320 * X ^ 3 - 880 * X ^ 4 - 1344 * X ^ 5 + 1680 * X ^ 6 + 2688 * X ^ 7 + 576 * X ^ 8 - 3360 * X ^ 9 - 1584 * X ^ 10 + 1920 * X ^ 11 + 208 * X ^ 12 - 224 * X ^ 13 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl8 : derivative ℚ (32 * X - 288 * X ^ 2 + 640 * X ^ 3 - 400 * X ^ 4 + 1344 * X ^ 5 - 2016 * X ^ 6 - 1024 * X ^ 7 - 2016 * X ^ 8 - 960 * X ^ 9 + 3520 * X ^ 10 + 384 * X ^ 11 + 3744 * X ^ 12 - 2016 * X ^ 13 + 960 * X ^ 14 - 1024 * X ^ 15 + 272 * X ^ 16 : PowerSeries ℚ) = 32 - 576 * X + 1920 * X ^ 2 - 1600 * X ^ 3 + 6720 * X ^ 4 - 12096 * X ^ 5 - 7168 * X ^ 6 - 16128 * X ^ 7 - 8640 * X ^ 8 + 35200 * X ^ 9 + 4224 * X ^ 10 + 44928 * X ^ 11 - 26208 * X ^ 12 + 13440 * X ^ 13 - 15360 * X ^ 14 + 4352 * X ^ 15 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl9 : derivative ℚ (32 - 352 * X + 912 * X ^ 2 - 1856 * X ^ 3 + 5440 * X ^ 4 - 4992 * X ^ 5 + 5824 * X ^ 6 - 14848 * X ^ 7 + 576 * X ^ 8 - 6400 * X ^ 9 + 5632 * X ^ 10 + 1536 * X ^ 11 - 2080 * X ^ 12 + 672 * X ^ 13 - 720 * X ^ 14 + 256 * X ^ 15 : PowerSeries ℚ) = -352 + 1824 * X - 5568 * X ^ 2 + 21760 * X ^ 3 - 24960 * X ^ 4 + 34944 * X ^ 5 - 103936 * X ^ 6 + 4608 * X ^ 7 - 57600 * X ^ 8 + 56320 * X ^ 9 + 16896 * X ^ 10 - 24960 * X ^ 11 + 8736 * X ^ 12 - 10080 * X ^ 13 + 3840 * X ^ 14 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma dl10 : derivative ℚ (320 * X ^ 3 - 880 * X ^ 4 - 1344 * X ^ 5 + 1680 * X ^ 6 + 2688 * X ^ 7 + 576 * X ^ 8 - 3360 * X ^ 9 - 1584 * X ^ 10 + 1920 * X ^ 11 + 208 * X ^ 12 - 224 * X ^ 13 : PowerSeries ℚ) = 960 * X ^ 2 - 3520 * X ^ 3 - 6720 * X ^ 4 + 10080 * X ^ 5 + 18816 * X ^ 6 + 4608 * X ^ 7 - 30240 * X ^ 8 - 15840 * X ^ 9 + 21120 * X ^ 10 + 2496 * X ^ 11 - 2912 * X ^ 12 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

set_option maxHeartbeats 1600000 in
lemma hS' (S G : PowerSeries ℚ) (hS : S ^ 2 = (1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) (hG : 4 * X ^ 2 * (1 + X ^ 2) * S * G = (1 - X ^ 2) * (1 - X + X ^ 2 - S) * (1 - X - X ^ 2 - S)) : S ^ 2 = 1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4 := by
  linear_combination hS

set_option maxHeartbeats 1600000 in
lemma hG' (S G : PowerSeries ℚ) (hS : S ^ 2 = (1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) (hG : 4 * X ^ 2 * (1 + X ^ 2) * S * G = (1 - X ^ 2) * (1 - X + X ^ 2 - S) * (1 - X - X ^ 2 - S)) : (4 * X ^ 2 - 8 * X ^ 3 - 16 * X ^ 5 - 8 * X ^ 7 + 4 * X ^ 8) * G = (-2 + 6 * X - 4 * X ^ 3 - 4 * X ^ 4 + 6 * X ^ 6 - 2 * X ^ 7) + (2 - 4 * X - 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 5) * S := by
  linear_combination (S) * hG + (-2 + S + 2 * X + 2 * X ^ 2 - 4 * X ^ 2 * G - X ^ 2 * S - 2 * X ^ 3 - 4 * X ^ 4 * G) * hS

set_option maxHeartbeats 1600000 in
lemma hODE (S G : PowerSeries ℚ) (hS : S ^ 2 = (1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) (hG : 4 * X ^ 2 * (1 + X ^ 2) * S * G = (1 - X ^ 2) * (1 - X + X ^ 2 - S) * (1 - X - X ^ 2 - S)) : (32 * X - 176 * X ^ 2 + 304 * X ^ 3 - 464 * X ^ 4 + 1088 * X ^ 5 - 832 * X ^ 6 + 832 * X ^ 7 - 1856 * X ^ 8 + 64 * X ^ 9 - 640 * X ^ 10 + 512 * X ^ 11 + 128 * X ^ 12 - 160 * X ^ 13 + 48 * X ^ 14 - 48 * X ^ 15 + 16 * X ^ 16) * G + (16 * X ^ 2 - 96 * X ^ 3 + 160 * X ^ 4 - 80 * X ^ 5 + 224 * X ^ 6 - 288 * X ^ 7 - 128 * X ^ 8 - 224 * X ^ 9 - 96 * X ^ 10 + 320 * X ^ 11 + 32 * X ^ 12 + 288 * X ^ 13 - 144 * X ^ 14 + 64 * X ^ 15 - 64 * X ^ 16 + 16 * X ^ 17) * derivative ℚ G = 80 * X ^ 4 - 176 * X ^ 5 - 224 * X ^ 6 + 240 * X ^ 7 + 336 * X ^ 8 + 64 * X ^ 9 - 336 * X ^ 10 - 144 * X ^ 11 + 160 * X ^ 12 + 16 * X ^ 13 - 16 * X ^ 14 := by
  have h := ode S (1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4) (4 * X ^ 2 - 8 * X ^ 3 - 16 * X ^ 5 - 8 * X ^ 7 + 4 * X ^ 8) (-2 + 6 * X - 4 * X ^ 3 - 4 * X ^ 4 + 6 * X ^ 6 - 2 * X ^ 7) (2 - 4 * X - 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 5) G (hS' S G hS hG) (hG' S G hS hG)
  simp only [dl1, dl2, dl3, dl4] at h
  linear_combination h

set_option maxHeartbeats 1600000 in
lemma hu : (16 - 160 * X + 560 * X ^ 2 - 704 * X ^ 3 + 80 * X ^ 4 - 544 * X ^ 5 + 1712 * X ^ 6 + 1088 * X ^ 7 - 1968 * X ^ 8 - 1760 * X ^ 9 - 2192 * X ^ 10 + 3136 * X ^ 11 + 1648 * X ^ 12 + 1376 * X ^ 13 - 816 * X ^ 14 - 1536 * X ^ 15 + 48 * X ^ 16 - 544 * X ^ 17 + 720 * X ^ 18 - 256 * X ^ 19 + 176 * X ^ 20 - 96 * X ^ 21 + 16 * X ^ 22 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

set_option maxHeartbeats 1600000 in
lemma hT (S G : PowerSeries ℚ) (hS : S ^ 2 = (1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) (hG : 4 * X ^ 2 * (1 + X ^ 2) * S * G = (1 - X ^ 2) * (1 - X + X ^ 2 - S) * (1 - X - X ^ 2 - S)) : (294266 - 353832 * X + 322852 * X ^ 2 + 265156 * X ^ 3 - 240744 * X ^ 4 - 129424 * X ^ 5 + 556224 * X ^ 6 - 434550 * X ^ 7) * G + (-103010 * X + 308070 * X ^ 2 - 279568 * X ^ 3 + 124016 * X ^ 4 + 45648 * X ^ 5 - 553962 * X ^ 6 + 1598454 * X ^ 7 - 830156 * X ^ 8) * derivative ℚ G + (-30461 * X ^ 2 + 27667 * X ^ 3 + 36170 * X ^ 4 - 319262 * X ^ 5 + 423062 * X ^ 6 - 278542 * X ^ 7 + 594571 * X ^ 8 - 251041 * X ^ 9) * derivative ℚ (derivative ℚ G) + (13230 * X ^ 3 - 44206 * X ^ 4 + 35492 * X ^ 5 - 52920 * X ^ 6 + 70984 * X ^ 7 - 26460 * X ^ 8 + 48722 * X ^ 9 - 17746 * X ^ 10) * derivative ℚ (derivative ℚ (derivative ℚ G)) - (-118150 * X ^ 3 - 26214 * X ^ 4 + 145420 * X ^ 5) = 0 := by
  have h0 := hODE S G hS hG
  have h1 := ode_d1 (16 * X ^ 2 - 96 * X ^ 3 + 160 * X ^ 4 - 80 * X ^ 5 + 224 * X ^ 6 - 288 * X ^ 7 - 128 * X ^ 8 - 224 * X ^ 9 - 96 * X ^ 10 + 320 * X ^ 11 + 32 * X ^ 12 + 288 * X ^ 13 - 144 * X ^ 14 + 64 * X ^ 15 - 64 * X ^ 16 + 16 * X ^ 17) (32 * X - 288 * X ^ 2 + 640 * X ^ 3 - 400 * X ^ 4 + 1344 * X ^ 5 - 2016 * X ^ 6 - 1024 * X ^ 7 - 2016 * X ^ 8 - 960 * X ^ 9 + 3520 * X ^ 10 + 384 * X ^ 11 + 3744 * X ^ 12 - 2016 * X ^ 13 + 960 * X ^ 14 - 1024 * X ^ 15 + 272 * X ^ 16) (32 * X - 176 * X ^ 2 + 304 * X ^ 3 - 464 * X ^ 4 + 1088 * X ^ 5 - 832 * X ^ 6 + 832 * X ^ 7 - 1856 * X ^ 8 + 64 * X ^ 9 - 640 * X ^ 10 + 512 * X ^ 11 + 128 * X ^ 12 - 160 * X ^ 13 + 48 * X ^ 14 - 48 * X ^ 15 + 16 * X ^ 16) (32 - 352 * X + 912 * X ^ 2 - 1856 * X ^ 3 + 5440 * X ^ 4 - 4992 * X ^ 5 + 5824 * X ^ 6 - 14848 * X ^ 7 + 576 * X ^ 8 - 6400 * X ^ 9 + 5632 * X ^ 10 + 1536 * X ^ 11 - 2080 * X ^ 12 + 672 * X ^ 13 - 720 * X ^ 14 + 256 * X ^ 15) (80 * X ^ 4 - 176 * X ^ 5 - 224 * X ^ 6 + 240 * X ^ 7 + 336 * X ^ 8 + 64 * X ^ 9 - 336 * X ^ 10 - 144 * X ^ 11 + 160 * X ^ 12 + 16 * X ^ 13 - 16 * X ^ 14) (320 * X ^ 3 - 880 * X ^ 4 - 1344 * X ^ 5 + 1680 * X ^ 6 + 2688 * X ^ 7 + 576 * X ^ 8 - 3360 * X ^ 9 - 1584 * X ^ 10 + 1920 * X ^ 11 + 208 * X ^ 12 - 224 * X ^ 13) G dl5 dl6 dl7 h0
  have h2 := ode_d2 (16 * X ^ 2 - 96 * X ^ 3 + 160 * X ^ 4 - 80 * X ^ 5 + 224 * X ^ 6 - 288 * X ^ 7 - 128 * X ^ 8 - 224 * X ^ 9 - 96 * X ^ 10 + 320 * X ^ 11 + 32 * X ^ 12 + 288 * X ^ 13 - 144 * X ^ 14 + 64 * X ^ 15 - 64 * X ^ 16 + 16 * X ^ 17) (32 * X - 288 * X ^ 2 + 640 * X ^ 3 - 400 * X ^ 4 + 1344 * X ^ 5 - 2016 * X ^ 6 - 1024 * X ^ 7 - 2016 * X ^ 8 - 960 * X ^ 9 + 3520 * X ^ 10 + 384 * X ^ 11 + 3744 * X ^ 12 - 2016 * X ^ 13 + 960 * X ^ 14 - 1024 * X ^ 15 + 272 * X ^ 16) (32 - 576 * X + 1920 * X ^ 2 - 1600 * X ^ 3 + 6720 * X ^ 4 - 12096 * X ^ 5 - 7168 * X ^ 6 - 16128 * X ^ 7 - 8640 * X ^ 8 + 35200 * X ^ 9 + 4224 * X ^ 10 + 44928 * X ^ 11 - 26208 * X ^ 12 + 13440 * X ^ 13 - 15360 * X ^ 14 + 4352 * X ^ 15) (32 * X - 176 * X ^ 2 + 304 * X ^ 3 - 464 * X ^ 4 + 1088 * X ^ 5 - 832 * X ^ 6 + 832 * X ^ 7 - 1856 * X ^ 8 + 64 * X ^ 9 - 640 * X ^ 10 + 512 * X ^ 11 + 128 * X ^ 12 - 160 * X ^ 13 + 48 * X ^ 14 - 48 * X ^ 15 + 16 * X ^ 16) (32 - 352 * X + 912 * X ^ 2 - 1856 * X ^ 3 + 5440 * X ^ 4 - 4992 * X ^ 5 + 5824 * X ^ 6 - 14848 * X ^ 7 + 576 * X ^ 8 - 6400 * X ^ 9 + 5632 * X ^ 10 + 1536 * X ^ 11 - 2080 * X ^ 12 + 672 * X ^ 13 - 720 * X ^ 14 + 256 * X ^ 15) (-352 + 1824 * X - 5568 * X ^ 2 + 21760 * X ^ 3 - 24960 * X ^ 4 + 34944 * X ^ 5 - 103936 * X ^ 6 + 4608 * X ^ 7 - 57600 * X ^ 8 + 56320 * X ^ 9 + 16896 * X ^ 10 - 24960 * X ^ 11 + 8736 * X ^ 12 - 10080 * X ^ 13 + 3840 * X ^ 14) (80 * X ^ 4 - 176 * X ^ 5 - 224 * X ^ 6 + 240 * X ^ 7 + 336 * X ^ 8 + 64 * X ^ 9 - 336 * X ^ 10 - 144 * X ^ 11 + 160 * X ^ 12 + 16 * X ^ 13 - 16 * X ^ 14) (320 * X ^ 3 - 880 * X ^ 4 - 1344 * X ^ 5 + 1680 * X ^ 6 + 2688 * X ^ 7 + 576 * X ^ 8 - 3360 * X ^ 9 - 1584 * X ^ 10 + 1920 * X ^ 11 + 208 * X ^ 12 - 224 * X ^ 13) (960 * X ^ 2 - 3520 * X ^ 3 - 6720 * X ^ 4 + 10080 * X ^ 5 + 18816 * X ^ 6 + 4608 * X ^ 7 - 30240 * X ^ 8 - 15840 * X ^ 9 + 21120 * X ^ 10 + 2496 * X ^ 11 - 2912 * X ^ 12) G dl5 dl8 dl6 dl9 dl7 dl10 h0
  have hc : (X ^ 1 * (16 - 160 * X + 560 * X ^ 2 - 704 * X ^ 3 + 80 * X ^ 4 - 544 * X ^ 5 + 1712 * X ^ 6 + 1088 * X ^ 7 - 1968 * X ^ 8 - 1760 * X ^ 9 - 2192 * X ^ 10 + 3136 * X ^ 11 + 1648 * X ^ 12 + 1376 * X ^ 13 - 816 * X ^ 14 - 1536 * X ^ 15 + 48 * X ^ 16 - 544 * X ^ 17 + 720 * X ^ 18 - 256 * X ^ 19 + 176 * X ^ 20 - 96 * X ^ 21 + 16 * X ^ 22) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu
  have hm : (X ^ 1 * (16 - 160 * X + 560 * X ^ 2 - 704 * X ^ 3 + 80 * X ^ 4 - 544 * X ^ 5 + 1712 * X ^ 6 + 1088 * X ^ 7 - 1968 * X ^ 8 - 1760 * X ^ 9 - 2192 * X ^ 10 + 3136 * X ^ 11 + 1648 * X ^ 12 + 1376 * X ^ 13 - 816 * X ^ 14 - 1536 * X ^ 15 + 48 * X ^ 16 - 544 * X ^ 17 + 720 * X ^ 18 - 256 * X ^ 19 + 176 * X ^ 20 - 96 * X ^ 21 + 16 * X ^ 22)) * ((294266 - 353832 * X + 322852 * X ^ 2 + 265156 * X ^ 3 - 240744 * X ^ 4 - 129424 * X ^ 5 + 556224 * X ^ 6 - 434550 * X ^ 7) * G + (-103010 * X + 308070 * X ^ 2 - 279568 * X ^ 3 + 124016 * X ^ 4 + 45648 * X ^ 5 - 553962 * X ^ 6 + 1598454 * X ^ 7 - 830156 * X ^ 8) * derivative ℚ G + (-30461 * X ^ 2 + 27667 * X ^ 3 + 36170 * X ^ 4 - 319262 * X ^ 5 + 423062 * X ^ 6 - 278542 * X ^ 7 + 594571 * X ^ 8 - 251041 * X ^ 9) * derivative ℚ (derivative ℚ G) + (13230 * X ^ 3 - 44206 * X ^ 4 + 35492 * X ^ 5 - 52920 * X ^ 6 + 70984 * X ^ 7 - 26460 * X ^ 8 + 48722 * X ^ 9 - 17746 * X ^ 10) * derivative ℚ (derivative ℚ (derivative ℚ G)) - (-118150 * X ^ 3 - 26214 * X ^ 4 + 145420 * X ^ 5)) = 0 := by
    linear_combination (256974 - 2175407 * X + 5807400 * X ^ 2 - 4170946 * X ^ 3 + 1670138 * X ^ 4 - 13062294 * X ^ 5 + 5260798 * X ^ 6 + 13004128 * X ^ 7 + 4003742 * X ^ 8 + 5806482 * X ^ 9 - 24720162 * X ^ 10 + 10807430 * X ^ 11 - 11048268 * X ^ 12 + 9193415 * X ^ 13 - 2096614 * X ^ 14) * h0 + (-109841 * X + 877797 * X ^ 2 - 2169411 * X ^ 3 + 1424236 * X ^ 4 - 621196 * X ^ 5 + 4395604 * X ^ 6 - 1874046 * X ^ 7 - 4208266 * X ^ 8 - 191802 * X ^ 9 - 1464292 * X ^ 10 + 5696980 * X ^ 11 - 2350268 * X ^ 12 + 2078135 * X ^ 13 - 1691123 * X ^ 14 + 370069 * X ^ 15) * h1 + (13230 * X ^ 2 - 97126 * X ^ 3 + 225546 * X ^ 4 - 146484 * X ^ 5 + 48404 * X ^ 6 - 340100 * X ^ 7 + 165184 * X ^ 8 + 296848 * X ^ 9 + 3880 * X ^ 10 + 74228 * X ^ 11 - 332340 * X ^ 12 + 128420 * X ^ 13 - 106158 * X ^ 14 + 84214 * X ^ 15 - 17746 * X ^ 16) * h2
  exact (mul_eq_zero.mp hm).resolve_left hc

set_option maxHeartbeats 1600000 in
lemma hTC (S G : PowerSeries ℚ) (hS : S ^ 2 = (1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) (hG : 4 * X ^ 2 * (1 + X ^ 2) * S * G = (1 - X ^ 2) * (1 - X + X ^ 2 - S) * (1 - X - X ^ 2 - S)) : C (294266 : ℚ) * (X ^ 0 * (G)) + C (-353832 : ℚ) * (X ^ 1 * (G)) + C (322852 : ℚ) * (X ^ 2 * (G)) + C (265156 : ℚ) * (X ^ 3 * (G)) + C (-240744 : ℚ) * (X ^ 4 * (G)) + C (-129424 : ℚ) * (X ^ 5 * (G)) + C (556224 : ℚ) * (X ^ 6 * (G)) + C (-434550 : ℚ) * (X ^ 7 * (G)) + C (-46089 : ℚ) * (X ^ 0 * (X * derivative ℚ G)) + C (191991 : ℚ) * (X ^ 1 * (X * derivative ℚ G)) + C (-244754 : ℚ) * (X ^ 2 * (X * derivative ℚ G)) + C (337438 : ℚ) * (X ^ 3 * (X * derivative ℚ G)) + C (-235446 : ℚ) * (X ^ 4 * (X * derivative ℚ G)) + C (-328340 : ℚ) * (X ^ 5 * (X * derivative ℚ G)) + C (1101327 : ℚ) * (X ^ 6 * (X * derivative ℚ G)) + C (-614607 : ℚ) * (X ^ 7 * (X * derivative ℚ G)) + C (-70151 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) + C (160285 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) + C (-70306 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) + C (-160502 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ G))) + C (210110 : ℚ) * (X ^ 4 * (X * derivative ℚ (X * derivative ℚ G))) + C (-199162 : ℚ) * (X ^ 5 * (X * derivative ℚ (X * derivative ℚ G))) + C (448405 : ℚ) * (X ^ 6 * (X * derivative ℚ (X * derivative ℚ G))) + C (-197803 : ℚ) * (X ^ 7 * (X * derivative ℚ (X * derivative ℚ G))) + C (13230 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (-44206 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (35492 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (-52920 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (70984 : ℚ) * (X ^ 4 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (-26460 : ℚ) * (X ^ 5 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (48722 : ℚ) * (X ^ 6 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (-17746 : ℚ) * (X ^ 7 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) - (C (-118150 : ℚ) * X ^ 3 + C (-26214 : ℚ) * X ^ 4 + C (145420 : ℚ) * X ^ 5) = 0 := by
  have h := hT S G hS hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h + (-70151 + 160285 * X - 70306 * X ^ 2 - 160502 * X ^ 3 + 210110 * X ^ 4 - 199162 * X ^ 5 + 448405 * X ^ 6 - 197803 * X ^ 7) * theta2 G + (13230 - 44206 * X + 35492 * X ^ 2 - 52920 * X ^ 3 + 70984 * X ^ 4 - 26460 * X ^ 5 + 48722 * X ^ 6 - 17746 * X ^ 7) * theta3 G

set_option maxHeartbeats 1600000 in
lemma hrec (S G : PowerSeries ℚ) (hS : S ^ 2 = (1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) (hG : 4 * X ^ 2 * (1 + X ^ 2) * S * G = (1 - X ^ 2) * (1 - X + X ^ 2 - S) * (1 - X - X ^ 2 - S)) (N : ℕ) : ((294266) * ((N : ℚ) + 7) ^ 0 + (-46089) * ((N : ℚ) + 7) ^ 1 + (-70151) * ((N : ℚ) + 7) ^ 2 + (13230) * ((N : ℚ) + 7) ^ 3) * coeff (N + 7) G + ((-341332) * ((N : ℚ) + 7) ^ 0 + (-261197) * ((N : ℚ) + 7) ^ 1 + (292903) * ((N : ℚ) + 7) ^ 2 + (-44206) * ((N : ℚ) + 7) ^ 3) * coeff (N + 6) G + ((247200) * ((N : ℚ) + 7) ^ 0 + (462374) * ((N : ℚ) + 7) ^ 1 + (-283258) * ((N : ℚ) + 7) ^ 2 + (35492) * ((N : ℚ) + 7) ^ 3) * coeff (N + 5) G + ((-762836) * ((N : ℚ) + 7) ^ 0 + (-128390) * ((N : ℚ) + 7) ^ 1 + (315778) * ((N : ℚ) + 7) ^ 2 + (-52920) * ((N : ℚ) + 7) ^ 3) * coeff (N + 4) G + ((-480176) * ((N : ℚ) + 7) ^ 0 + (1490906) * ((N : ℚ) + 7) ^ 1 + (-641698) * ((N : ℚ) + 7) ^ 2 + (70984) * ((N : ℚ) + 7) ^ 3) * coeff (N + 3) G + ((-159274) * ((N : ℚ) + 7) ^ 0 + (-321220) * ((N : ℚ) + 7) ^ 1 + (197738) * ((N : ℚ) + 7) ^ 2 + (-26460) * ((N : ℚ) + 7) ^ 3) * coeff (N + 2) G + ((-433110) * ((N : ℚ) + 7) ^ 0 + (982443) * ((N : ℚ) + 7) ^ 1 + (-428591) * ((N : ℚ) + 7) ^ 2 + (48722) * ((N : ℚ) + 7) ^ 3) * coeff (N + 1) G + ((262230) * ((N : ℚ) + 7) ^ 0 + (-454027) * ((N : ℚ) + 7) ^ 1 + (174863) * ((N : ℚ) + 7) ^ 2 + (-17746) * ((N : ℚ) + 7) ^ 3) * coeff (N + 0) G = 0 := by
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
  have e7_0 : coeff (N + 7) (X ^ 7 * (G)) = ((N : ℚ) + 0) ^ 0 * coeff (N + 0) G := by
    rw [show N + 7 = N + 0 + 7 from rfl, coeff_X_pow_mul]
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
  have e7_1 : coeff (N + 7) (X ^ 7 * (X * derivative ℚ G)) = ((N : ℚ) + 0) ^ 1 * coeff (N + 0) G := by
    rw [show N + 7 = N + 0 + 7 from rfl, coeff_X_pow_mul, coeff_theta]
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
  have e7_2 : coeff (N + 7) (X ^ 7 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 0) ^ 2 * coeff (N + 0) G := by
    rw [show N + 7 = N + 0 + 7 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e0_3 : coeff (N + 7) (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 7) ^ 3 * coeff (N + 7) G := by
    rw [show N + 7 = N + 7 + 0 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e1_3 : coeff (N + 7) (X ^ 1 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 6) ^ 3 * coeff (N + 6) G := by
    rw [show N + 7 = N + 6 + 1 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e2_3 : coeff (N + 7) (X ^ 2 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 5) ^ 3 * coeff (N + 5) G := by
    rw [show N + 7 = N + 5 + 2 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e3_3 : coeff (N + 7) (X ^ 3 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 4) ^ 3 * coeff (N + 4) G := by
    rw [show N + 7 = N + 4 + 3 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e4_3 : coeff (N + 7) (X ^ 4 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 3) ^ 3 * coeff (N + 3) G := by
    rw [show N + 7 = N + 3 + 4 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e5_3 : coeff (N + 7) (X ^ 5 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 2) ^ 3 * coeff (N + 2) G := by
    rw [show N + 7 = N + 2 + 5 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e6_3 : coeff (N + 7) (X ^ 6 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 1) ^ 3 * coeff (N + 1) G := by
    rw [show N + 7 = N + 1 + 6 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e7_3 : coeff (N + 7) (X ^ 7 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 0) ^ 3 * coeff (N + 0) G := by
    rw [show N + 7 = N + 0 + 7 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have s3 : coeff (N + 7) (X ^ 3 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s4 : coeff (N + 7) (X ^ 4 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s5 : coeff (N + 7) (X ^ 5 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [map_add, map_sub, coeff_C_mul, e0_0, e1_0, e2_0, e3_0, e4_0, e5_0, e6_0, e7_0, e0_1, e1_1, e2_1, e3_1, e4_1, e5_1, e6_1, e7_1, e0_2, e1_2, e2_2, e3_2, e4_2, e5_2, e6_2, e7_2, e0_3, e1_3, e2_3, e3_3, e4_3, e5_3, e6_3, e7_3, s3, s4, s5, map_zero, mul_zero, sub_zero, add_zero] at h
  linear_combination h

end OMA.P202846

theorem OMA.solution : type_of% @OMA.S_oeis_a202846.main := by
  intro S G hS _ hG n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 7 := ⟨n - 7, by omega⟩
  have h := OMA.P202846.hrec S G hS hG N
  have t1 : N + 7 - 1 = N + 6 := by omega
  have t2 : N + 7 - 2 = N + 5 := by omega
  have t3 : N + 7 - 3 = N + 4 := by omega
  have t4 : N + 7 - 4 = N + 3 := by omega
  have t5 : N + 7 - 5 = N + 2 := by omega
  have t6 : N + 7 - 6 = N + 1 := by omega
  have t7 : N + 7 - 7 = N + 0 := by omega
  simp only [t1, t2, t3, t4, t5, t6, t7]
  push_cast
  linear_combination h
