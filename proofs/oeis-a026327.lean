import OMAStatements.S_oeis_a026327
import Mathlib

namespace OMA.P026327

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

lemma dl1 : derivative ℚ (16 * X ^ 10 : PowerSeries ℚ) = 160 * X ^ 9 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl2 : derivative ℚ (8 * X ^ 2 - 56 * X ^ 3 + 120 * X ^ 4 - 40 * X ^ 5 - 120 * X ^ 6 + 72 * X ^ 7 + 16 * X ^ 8 : PowerSeries ℚ) = 16 * X - 168 * X ^ 2 + 480 * X ^ 3 - 200 * X ^ 4 - 720 * X ^ 5 + 504 * X ^ 6 + 128 * X ^ 7 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl3 : derivative ℚ (1 - 2 * X - 3 * X ^ 2 : PowerSeries ℚ) = -2 - 6 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl4 : derivative ℚ (-8 * X ^ 2 + 48 * X ^ 3 - 88 * X ^ 4 + 32 * X ^ 5 + 40 * X ^ 6 - 16 * X ^ 7 : PowerSeries ℚ) = -16 * X + 144 * X ^ 2 - 352 * X ^ 3 + 160 * X ^ 4 + 240 * X ^ 5 - 112 * X ^ 6 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl5 : derivative ℚ (-256 * X ^ 12 + 2048 * X ^ 13 - 5120 * X ^ 14 + 2048 * X ^ 15 + 7680 * X ^ 16 - 6144 * X ^ 17 - 2816 * X ^ 18 + 1536 * X ^ 19 : PowerSeries ℚ) = -3072 * X ^ 11 + 26624 * X ^ 12 - 71680 * X ^ 13 + 30720 * X ^ 14 + 122880 * X ^ 15 - 104448 * X ^ 16 - 50688 * X ^ 17 + 29184 * X ^ 18 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl6 : derivative ℚ (-2048 * X ^ 11 + 14592 * X ^ 12 - 31488 * X ^ 13 + 8448 * X ^ 14 + 38144 * X ^ 15 - 22784 * X ^ 16 - 8960 * X ^ 17 + 3072 * X ^ 18 : PowerSeries ℚ) = -22528 * X ^ 10 + 175104 * X ^ 11 - 409344 * X ^ 12 + 118272 * X ^ 13 + 572160 * X ^ 14 - 364544 * X ^ 15 - 152320 * X ^ 16 + 55296 * X ^ 17 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl7 : derivative ℚ (-2560 * X ^ 13 + 10240 * X ^ 14 - 10240 * X ^ 15 : PowerSeries ℚ) = -33280 * X ^ 12 + 143360 * X ^ 13 - 153600 * X ^ 14 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma hS' (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hG : (2 * X ^ 2 * (1 - 2 * X) * (1 - X + S) - 4 * X ^ 4 * (1 - X)) * G = (1 - 2 * X) * (1 - X - S) ^ 2) : S ^ 2 = 1 - 2 * X - 3 * X ^ 2 := by
  linear_combination hS

lemma hG' (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hG : (2 * X ^ 2 * (1 - 2 * X) * (1 - X + S) - 4 * X ^ 4 * (1 - X)) * G = (1 - 2 * X) * (1 - X - S) ^ 2) : (16 * X ^ 10) * G = (8 * X ^ 2 - 56 * X ^ 3 + 120 * X ^ 4 - 40 * X ^ 5 - 120 * X ^ 6 + 72 * X ^ 7 + 16 * X ^ 8) + (-8 * X ^ 2 + 48 * X ^ 3 - 88 * X ^ 4 + 32 * X ^ 5 + 40 * X ^ 6 - 16 * X ^ 7) * S := by
  linear_combination (2 * X ^ 2 - 2 * X ^ 2 * S - 6 * X ^ 3 + 4 * X ^ 3 * S + 4 * X ^ 5) * hG + (6 * X ^ 2 - 2 * X ^ 2 * S - 30 * X ^ 3 + 8 * X ^ 3 * S + 44 * X ^ 4 + 4 * X ^ 4 * G - 8 * X ^ 4 * S - 12 * X ^ 5 - 16 * X ^ 5 * G - 8 * X ^ 6 + 16 * X ^ 6 * G) * hS

lemma hODE (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hG : (2 * X ^ 2 * (1 - 2 * X) * (1 - X + S) - 4 * X ^ 4 * (1 - X)) * G = (1 - 2 * X) * (1 - X - S) ^ 2) : (-2048 * X ^ 11 + 14592 * X ^ 12 - 31488 * X ^ 13 + 8448 * X ^ 14 + 38144 * X ^ 15 - 22784 * X ^ 16 - 8960 * X ^ 17 + 3072 * X ^ 18) * G + (-256 * X ^ 12 + 2048 * X ^ 13 - 5120 * X ^ 14 + 2048 * X ^ 15 + 7680 * X ^ 16 - 6144 * X ^ 17 - 2816 * X ^ 18 + 1536 * X ^ 19) * derivative ℚ G = -2560 * X ^ 13 + 10240 * X ^ 14 - 10240 * X ^ 15 := by
  have h := ode S (1 - 2 * X - 3 * X ^ 2) (16 * X ^ 10) (8 * X ^ 2 - 56 * X ^ 3 + 120 * X ^ 4 - 40 * X ^ 5 - 120 * X ^ 6 + 72 * X ^ 7 + 16 * X ^ 8) (-8 * X ^ 2 + 48 * X ^ 3 - 88 * X ^ 4 + 32 * X ^ 5 + 40 * X ^ 6 - 16 * X ^ 7) G (hS' S G hS hG) (hG' S G hS hG)
  simp only [dl1, dl2, dl3, dl4] at h
  linear_combination h

lemma hu : (-256 + 1024 * X - 768 * X ^ 2 - 512 * X ^ 3 + 256 * X ^ 4 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma hT (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hG : (2 * X ^ 2 * (1 - 2 * X) * (1 - X + S) - 4 * X ^ 4 * (1 - X)) * G = (1 - 2 * X) * (1 - X - S) ^ 2) : (16 - 57 * X + 66 * X ^ 2 - 56 * X ^ 3 + 72 * X ^ 4) * G + (-7 * X + 39 * X ^ 2 - 48 * X ^ 3 - 40 * X ^ 4 + 72 * X ^ 5) * derivative ℚ G + (-X ^ 2 + 6 * X ^ 3 - 9 * X ^ 4 - 4 * X ^ 5 + 12 * X ^ 6) * derivative ℚ (derivative ℚ G) - (0) = 0 := by
  have h0 := hODE S G hS hG
  have h1 := ode_d1 (-256 * X ^ 12 + 2048 * X ^ 13 - 5120 * X ^ 14 + 2048 * X ^ 15 + 7680 * X ^ 16 - 6144 * X ^ 17 - 2816 * X ^ 18 + 1536 * X ^ 19) (-3072 * X ^ 11 + 26624 * X ^ 12 - 71680 * X ^ 13 + 30720 * X ^ 14 + 122880 * X ^ 15 - 104448 * X ^ 16 - 50688 * X ^ 17 + 29184 * X ^ 18) (-2048 * X ^ 11 + 14592 * X ^ 12 - 31488 * X ^ 13 + 8448 * X ^ 14 + 38144 * X ^ 15 - 22784 * X ^ 16 - 8960 * X ^ 17 + 3072 * X ^ 18) (-22528 * X ^ 10 + 175104 * X ^ 11 - 409344 * X ^ 12 + 118272 * X ^ 13 + 572160 * X ^ 14 - 364544 * X ^ 15 - 152320 * X ^ 16 + 55296 * X ^ 17) (-2560 * X ^ 13 + 10240 * X ^ 14 - 10240 * X ^ 15) (-33280 * X ^ 12 + 143360 * X ^ 13 - 153600 * X ^ 14) G dl5 dl6 dl7 h0
  have hc : (X ^ 11 * (-256 + 1024 * X - 768 * X ^ 2 - 512 * X ^ 3 + 256 * X ^ 4) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu
  have hm : (X ^ 11 * (-256 + 1024 * X - 768 * X ^ 2 - 512 * X ^ 3 + 256 * X ^ 4)) * ((16 - 57 * X + 66 * X ^ 2 - 56 * X ^ 3 + 72 * X ^ 4) * G + (-7 * X + 39 * X ^ 2 - 48 * X ^ 3 - 40 * X ^ 4 + 72 * X ^ 5) * derivative ℚ G + (-X ^ 2 + 6 * X ^ 3 - 9 * X ^ 4 - 4 * X ^ 5 + 12 * X ^ 6) * derivative ℚ (derivative ℚ G) - (0)) = 0 := by
    linear_combination (13 - 30 * X) * h0 + (-X + 2 * X ^ 2) * h1
  exact (mul_eq_zero.mp hm).resolve_left hc

lemma hTC (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hG : (2 * X ^ 2 * (1 - 2 * X) * (1 - X + S) - 4 * X ^ 4 * (1 - X)) * G = (1 - 2 * X) * (1 - X - S) ^ 2) : C (16 : ℚ) * (X ^ 0 * (G)) + C (-57 : ℚ) * (X ^ 1 * (G)) + C (66 : ℚ) * (X ^ 2 * (G)) + C (-56 : ℚ) * (X ^ 3 * (G)) + C (72 : ℚ) * (X ^ 4 * (G)) + C (-6 : ℚ) * (X ^ 0 * (X * derivative ℚ G)) + C (33 : ℚ) * (X ^ 1 * (X * derivative ℚ G)) + C (-39 : ℚ) * (X ^ 2 * (X * derivative ℚ G)) + C (-36 : ℚ) * (X ^ 3 * (X * derivative ℚ G)) + C (60 : ℚ) * (X ^ 4 * (X * derivative ℚ G)) + C (-1 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) + C (6 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) + C (-9 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) + C (-4 : ℚ) * (X ^ 3 * (X * derivative ℚ (X * derivative ℚ G))) + C (12 : ℚ) * (X ^ 4 * (X * derivative ℚ (X * derivative ℚ G))) - (0) = 0 := by
  have h := hT S G hS hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h + (-1 + 6 * X - 9 * X ^ 2 - 4 * X ^ 3 + 12 * X ^ 4) * theta2 G

lemma hrec (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hG : (2 * X ^ 2 * (1 - 2 * X) * (1 - X + S) - 4 * X ^ 4 * (1 - X)) * G = (1 - 2 * X) * (1 - X - S) ^ 2) (N : ℕ) : ((16) * ((N : ℚ) + 6) ^ 0 + (-6) * ((N : ℚ) + 6) ^ 1 + (-1) * ((N : ℚ) + 6) ^ 2) * coeff (N + 6) G + ((-84) * ((N : ℚ) + 6) ^ 0 + (21) * ((N : ℚ) + 6) ^ 1 + (6) * ((N : ℚ) + 6) ^ 2) * coeff (N + 5) G + ((108) * ((N : ℚ) + 6) ^ 0 + (-3) * ((N : ℚ) + 6) ^ 1 + (-9) * ((N : ℚ) + 6) ^ 2) * coeff (N + 4) G + ((16) * ((N : ℚ) + 6) ^ 0 + (-12) * ((N : ℚ) + 6) ^ 1 + (-4) * ((N : ℚ) + 6) ^ 2) * coeff (N + 3) G + ((24) * ((N : ℚ) + 6) ^ 0 + (-36) * ((N : ℚ) + 6) ^ 1 + (12) * ((N : ℚ) + 6) ^ 2) * coeff (N + 2) G = 0 := by
  have h := congrArg (coeff (N + 6)) (hTC S G hS hG)
  have e0_0 : coeff (N + 6) (X ^ 0 * (G)) = ((N : ℚ) + 6) ^ 0 * coeff (N + 6) G := by
    rw [show N + 6 = N + 6 + 0 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e1_0 : coeff (N + 6) (X ^ 1 * (G)) = ((N : ℚ) + 5) ^ 0 * coeff (N + 5) G := by
    rw [show N + 6 = N + 5 + 1 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e2_0 : coeff (N + 6) (X ^ 2 * (G)) = ((N : ℚ) + 4) ^ 0 * coeff (N + 4) G := by
    rw [show N + 6 = N + 4 + 2 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e3_0 : coeff (N + 6) (X ^ 3 * (G)) = ((N : ℚ) + 3) ^ 0 * coeff (N + 3) G := by
    rw [show N + 6 = N + 3 + 3 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e4_0 : coeff (N + 6) (X ^ 4 * (G)) = ((N : ℚ) + 2) ^ 0 * coeff (N + 2) G := by
    rw [show N + 6 = N + 2 + 4 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e0_1 : coeff (N + 6) (X ^ 0 * (X * derivative ℚ G)) = ((N : ℚ) + 6) ^ 1 * coeff (N + 6) G := by
    rw [show N + 6 = N + 6 + 0 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e1_1 : coeff (N + 6) (X ^ 1 * (X * derivative ℚ G)) = ((N : ℚ) + 5) ^ 1 * coeff (N + 5) G := by
    rw [show N + 6 = N + 5 + 1 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e2_1 : coeff (N + 6) (X ^ 2 * (X * derivative ℚ G)) = ((N : ℚ) + 4) ^ 1 * coeff (N + 4) G := by
    rw [show N + 6 = N + 4 + 2 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e3_1 : coeff (N + 6) (X ^ 3 * (X * derivative ℚ G)) = ((N : ℚ) + 3) ^ 1 * coeff (N + 3) G := by
    rw [show N + 6 = N + 3 + 3 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e4_1 : coeff (N + 6) (X ^ 4 * (X * derivative ℚ G)) = ((N : ℚ) + 2) ^ 1 * coeff (N + 2) G := by
    rw [show N + 6 = N + 2 + 4 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e0_2 : coeff (N + 6) (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 6) ^ 2 * coeff (N + 6) G := by
    rw [show N + 6 = N + 6 + 0 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e1_2 : coeff (N + 6) (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 5) ^ 2 * coeff (N + 5) G := by
    rw [show N + 6 = N + 5 + 1 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e2_2 : coeff (N + 6) (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 4) ^ 2 * coeff (N + 4) G := by
    rw [show N + 6 = N + 4 + 2 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e3_2 : coeff (N + 6) (X ^ 3 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 3) ^ 2 * coeff (N + 3) G := by
    rw [show N + 6 = N + 3 + 3 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have e4_2 : coeff (N + 6) (X ^ 4 * (X * derivative ℚ (X * derivative ℚ G))) = ((N : ℚ) + 2) ^ 2 * coeff (N + 2) G := by
    rw [show N + 6 = N + 2 + 4 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  simp only [map_add, map_sub, coeff_C_mul, e0_0, e1_0, e2_0, e3_0, e4_0, e0_1, e1_1, e2_1, e3_1, e4_1, e0_2, e1_2, e2_2, e3_2, e4_2, map_zero, mul_zero, sub_zero, add_zero] at h
  linear_combination h

end OMA.P026327

theorem OMA.solution : type_of% @OMA.S_oeis_a026327.main := by
  intro S G hS _ hG n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 6 := ⟨n - 6, by omega⟩
  have h := OMA.P026327.hrec S G hS hG N
  have t1 : N + 6 - 1 = N + 5 := by omega
  have t2 : N + 6 - 2 = N + 4 := by omega
  have t3 : N + 6 - 3 = N + 3 := by omega
  have t4 : N + 6 - 4 = N + 2 := by omega
  simp only [t1, t2, t3, t4]
  push_cast
  linear_combination h
