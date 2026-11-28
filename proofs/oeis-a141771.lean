import OMAStatements.S_oeis_a141771
import Mathlib

namespace OMA.P141771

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

lemma dl1 : derivative ℚ (-256 * X ^ 5 + 1024 * X ^ 6 : PowerSeries ℚ) = -1280 * X ^ 4 + 6144 * X ^ 5 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl2 : derivative ℚ (-128 * X ^ 4 + 640 * X ^ 5 - 640 * X ^ 6 + 512 * X ^ 7 : PowerSeries ℚ) = -512 * X ^ 3 + 3200 * X ^ 4 - 3840 * X ^ 5 + 3584 * X ^ 6 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl3 : derivative ℚ (1 - 4 * X : PowerSeries ℚ) = -4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl4 : derivative ℚ (128 * X ^ 4 - 640 * X ^ 5 + 384 * X ^ 6 : PowerSeries ℚ) = 512 * X ^ 3 - 3200 * X ^ 4 + 2304 * X ^ 5 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl5 : derivative ℚ (-65536 * X ^ 9 + 851968 * X ^ 10 - 3866624 * X ^ 11 + 6815744 * X ^ 12 - 3145728 * X ^ 13 : PowerSeries ℚ) = -589824 * X ^ 8 + 8519680 * X ^ 9 - 42532864 * X ^ 10 + 81788928 * X ^ 11 - 40894464 * X ^ 12 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl6 : derivative ℚ (-65536 * X ^ 8 + 655360 * X ^ 9 - 2031616 * X ^ 10 + 1441792 * X ^ 11 + 1572864 * X ^ 12 : PowerSeries ℚ) = -524288 * X ^ 7 + 5898240 * X ^ 8 - 20316160 * X ^ 9 + 15859712 * X ^ 10 + 18874368 * X ^ 11 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl7 : derivative ℚ (-65536 * X ^ 8 + 524288 * X ^ 9 - 917504 * X ^ 10 - 1310720 * X ^ 11 + 3342336 * X ^ 12 - 786432 * X ^ 13 : PowerSeries ℚ) = -524288 * X ^ 7 + 4718592 * X ^ 8 - 9175040 * X ^ 9 - 14417920 * X ^ 10 + 40108032 * X ^ 11 - 10223616 * X ^ 12 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl8 : derivative ℚ (-589824 * X ^ 8 + 8519680 * X ^ 9 - 42532864 * X ^ 10 + 81788928 * X ^ 11 - 40894464 * X ^ 12 : PowerSeries ℚ) = -4718592 * X ^ 7 + 76677120 * X ^ 8 - 425328640 * X ^ 9 + 899678208 * X ^ 10 - 490733568 * X ^ 11 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl9 : derivative ℚ (-524288 * X ^ 7 + 5898240 * X ^ 8 - 20316160 * X ^ 9 + 15859712 * X ^ 10 + 18874368 * X ^ 11 : PowerSeries ℚ) = -3670016 * X ^ 6 + 47185920 * X ^ 7 - 182845440 * X ^ 8 + 158597120 * X ^ 9 + 207618048 * X ^ 10 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl10 : derivative ℚ (-524288 * X ^ 7 + 4718592 * X ^ 8 - 9175040 * X ^ 9 - 14417920 * X ^ 10 + 40108032 * X ^ 11 - 10223616 * X ^ 12 : PowerSeries ℚ) = -3670016 * X ^ 6 + 37748736 * X ^ 7 - 82575360 * X ^ 8 - 144179200 * X ^ 9 + 441188352 * X ^ 10 - 122683392 * X ^ 11 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma hS' (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 4 * X) (hG : 2 * X * S * (1 + S) ^ 3 * G = (1 - S) * S * (1 + S) ^ 3 + 16 * X ^ 4) : S ^ 2 = 1 - 4 * X := by
  linear_combination hS

lemma hG' (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 4 * X) (hG : 2 * X * S * (1 + S) ^ 3 * G = (1 - S) * S * (1 + S) ^ 3 + 16 * X ^ 4) : (-256 * X ^ 5 + 1024 * X ^ 6) * G = (-128 * X ^ 4 + 640 * X ^ 5 - 640 * X ^ 6 + 512 * X ^ 7) + (128 * X ^ 4 - 640 * X ^ 5 + 384 * X ^ 6) * S := by
  linear_combination (8 * X - 8 * X * S - 40 * X ^ 2 + 24 * X ^ 2 * S + 32 * X ^ 3) * hG + (-8 * X * S - 8 * X * S ^ 2 + 8 * X * S ^ 3 + 8 * X * S ^ 4 + 8 * X ^ 2 * S + 16 * X ^ 2 * S * G + 24 * X ^ 2 * S ^ 2 + 32 * X ^ 2 * S ^ 2 * G - 8 * X ^ 2 * S ^ 3 + 16 * X ^ 2 * S ^ 3 * G - 24 * X ^ 2 * S ^ 4 - 16 * X ^ 3 * S * G + 32 * X ^ 3 * S ^ 2 - 64 * X ^ 3 * S ^ 2 * G - 32 * X ^ 3 * S ^ 3 - 48 * X ^ 3 * S ^ 3 * G - 128 * X ^ 4 + 128 * X ^ 4 * S - 64 * X ^ 4 * S ^ 2 * G + 256 * X ^ 5 * G) * hS

lemma hODE (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 4 * X) (hG : 2 * X * S * (1 + S) ^ 3 * G = (1 - S) * S * (1 + S) ^ 3 + 16 * X ^ 4) : (-65536 * X ^ 8 + 655360 * X ^ 9 - 2031616 * X ^ 10 + 1441792 * X ^ 11 + 1572864 * X ^ 12) * G + (-65536 * X ^ 9 + 851968 * X ^ 10 - 3866624 * X ^ 11 + 6815744 * X ^ 12 - 3145728 * X ^ 13) * derivative ℚ G = -65536 * X ^ 8 + 524288 * X ^ 9 - 917504 * X ^ 10 - 1310720 * X ^ 11 + 3342336 * X ^ 12 - 786432 * X ^ 13 := by
  have h := ode S (1 - 4 * X) (-256 * X ^ 5 + 1024 * X ^ 6) (-128 * X ^ 4 + 640 * X ^ 5 - 640 * X ^ 6 + 512 * X ^ 7) (128 * X ^ 4 - 640 * X ^ 5 + 384 * X ^ 6) G (hS' S G hS hG) (hG' S G hS hG)
  simp only [dl1, dl2, dl3, dl4] at h
  linear_combination h

lemma hu : (-65536 + 1441792 * X - 13041664 * X ^ 2 + 61997056 * X ^ 3 - 163643392 * X ^ 4 + 231473152 * X ^ 5 - 154140672 * X ^ 6 + 37748736 * X ^ 7 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma hT (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 4 * X) (hG : 2 * X * S * (1 + S) ^ 3 * G = (1 - S) * S * (1 + S) ^ 3 + 16 * X ^ 4) : (-12 + 4 * X) * G + (-28 * X ^ 2) * derivative ℚ G + (9 * X ^ 2 - 46 * X ^ 3) * derivative ℚ (derivative ℚ G) + (X ^ 3 - 4 * X ^ 4) * derivative ℚ (derivative ℚ (derivative ℚ G)) - (-12 - 8 * X - 12 * X ^ 2) = 0 := by
  have h0 := hODE S G hS hG
  have h1 := ode_d1 (-65536 * X ^ 9 + 851968 * X ^ 10 - 3866624 * X ^ 11 + 6815744 * X ^ 12 - 3145728 * X ^ 13) (-589824 * X ^ 8 + 8519680 * X ^ 9 - 42532864 * X ^ 10 + 81788928 * X ^ 11 - 40894464 * X ^ 12) (-65536 * X ^ 8 + 655360 * X ^ 9 - 2031616 * X ^ 10 + 1441792 * X ^ 11 + 1572864 * X ^ 12) (-524288 * X ^ 7 + 5898240 * X ^ 8 - 20316160 * X ^ 9 + 15859712 * X ^ 10 + 18874368 * X ^ 11) (-65536 * X ^ 8 + 524288 * X ^ 9 - 917504 * X ^ 10 - 1310720 * X ^ 11 + 3342336 * X ^ 12 - 786432 * X ^ 13) (-524288 * X ^ 7 + 4718592 * X ^ 8 - 9175040 * X ^ 9 - 14417920 * X ^ 10 + 40108032 * X ^ 11 - 10223616 * X ^ 12) G dl5 dl6 dl7 h0
  have h2 := ode_d2 (-65536 * X ^ 9 + 851968 * X ^ 10 - 3866624 * X ^ 11 + 6815744 * X ^ 12 - 3145728 * X ^ 13) (-589824 * X ^ 8 + 8519680 * X ^ 9 - 42532864 * X ^ 10 + 81788928 * X ^ 11 - 40894464 * X ^ 12) (-4718592 * X ^ 7 + 76677120 * X ^ 8 - 425328640 * X ^ 9 + 899678208 * X ^ 10 - 490733568 * X ^ 11) (-65536 * X ^ 8 + 655360 * X ^ 9 - 2031616 * X ^ 10 + 1441792 * X ^ 11 + 1572864 * X ^ 12) (-524288 * X ^ 7 + 5898240 * X ^ 8 - 20316160 * X ^ 9 + 15859712 * X ^ 10 + 18874368 * X ^ 11) (-3670016 * X ^ 6 + 47185920 * X ^ 7 - 182845440 * X ^ 8 + 158597120 * X ^ 9 + 207618048 * X ^ 10) (-65536 * X ^ 8 + 524288 * X ^ 9 - 917504 * X ^ 10 - 1310720 * X ^ 11 + 3342336 * X ^ 12 - 786432 * X ^ 13) (-524288 * X ^ 7 + 4718592 * X ^ 8 - 9175040 * X ^ 9 - 14417920 * X ^ 10 + 40108032 * X ^ 11 - 10223616 * X ^ 12) (-3670016 * X ^ 6 + 37748736 * X ^ 7 - 82575360 * X ^ 8 - 144179200 * X ^ 9 + 441188352 * X ^ 10 - 122683392 * X ^ 11) G dl5 dl8 dl6 dl9 dl7 dl10 h0
  have hc : (X ^ 8 * (-65536 + 1441792 * X - 13041664 * X ^ 2 + 61997056 * X ^ 3 - 163643392 * X ^ 4 + 231473152 * X ^ 5 - 154140672 * X ^ 6 + 37748736 * X ^ 7) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu
  have hm : (X ^ 8 * (-65536 + 1441792 * X - 13041664 * X ^ 2 + 61997056 * X ^ 3 - 163643392 * X ^ 4 + 231473152 * X ^ 5 - 154140672 * X ^ 6 + 37748736 * X ^ 7)) * ((-12 + 4 * X) * G + (-28 * X ^ 2) * derivative ℚ G + (9 * X ^ 2 - 46 * X ^ 3) * derivative ℚ (derivative ℚ G) + (X ^ 3 - 4 * X ^ 4) * derivative ℚ (derivative ℚ (derivative ℚ G)) - (-12 - 8 * X - 12 * X ^ 2)) = 0 := by
    linear_combination (12 - 208 * X + 1252 * X ^ 2 - 2912 * X ^ 3 + 1824 * X ^ 4) * h0 + (-10 * X + 143 * X ^ 2 - 708 * X ^ 3 + 1352 * X ^ 4 - 672 * X ^ 5) * h1 + (X ^ 2 - 13 * X ^ 3 + 59 * X ^ 4 - 104 * X ^ 5 + 48 * X ^ 6) * h2
  exact (mul_eq_zero.mp hm).resolve_left hc

lemma hTC (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 4 * X) (hG : 2 * X * S * (1 + S) ^ 3 * G = (1 - S) * S * (1 + S) ^ 3 + 16 * X ^ 4) : C (-12 : ℚ) * (X ^ 0 * (G)) + C (4 : ℚ) * (X ^ 1 * (G)) + C (-7 : ℚ) * (X ^ 0 * (X * derivative ℚ G)) + C (10 : ℚ) * (X ^ 1 * (X * derivative ℚ G)) + C (6 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ G))) + C (-34 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ G))) + C (1 : ℚ) * (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) + C (-4 : ℚ) * (X ^ 1 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) - (C (-12 : ℚ) * X ^ 0 + C (-8 : ℚ) * X ^ 1 + C (-12 : ℚ) * X ^ 2) = 0 := by
  have h := hT S G hS hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h + (6 - 34 * X) * theta2 G + (1 - 4 * X) * theta3 G

lemma hrec (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 4 * X) (hG : 2 * X * S * (1 + S) ^ 3 * G = (1 - S) * S * (1 + S) ^ 3 + 16 * X ^ 4) (N : ℕ) : ((-12) * ((N : ℚ) + 3) ^ 0 + (-7) * ((N : ℚ) + 3) ^ 1 + (6) * ((N : ℚ) + 3) ^ 2 + (1) * ((N : ℚ) + 3) ^ 3) * coeff (N + 3) G + ((-36) * ((N : ℚ) + 3) ^ 0 + (66) * ((N : ℚ) + 3) ^ 1 + (-22) * ((N : ℚ) + 3) ^ 2 + (-4) * ((N : ℚ) + 3) ^ 3) * coeff (N + 2) G = 0 := by
  have h := congrArg (coeff (N + 3)) (hTC S G hS hG)
  have e0_0 : coeff (N + 3) (X ^ 0 * (G)) = ((N : ℚ) + 3) ^ 0 * coeff (N + 3) G := by
    rw [show N + 3 = N + 3 + 0 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e1_0 : coeff (N + 3) (X ^ 1 * (G)) = ((N : ℚ) + 2) ^ 0 * coeff (N + 2) G := by
    rw [show N + 3 = N + 2 + 1 from rfl, coeff_X_pow_mul]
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
  have e0_3 : coeff (N + 3) (X ^ 0 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 3) ^ 3 * coeff (N + 3) G := by
    rw [show N + 3 = N + 3 + 0 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have e1_3 : coeff (N + 3) (X ^ 1 * (X * derivative ℚ (X * derivative ℚ (X * derivative ℚ G)))) = ((N : ℚ) + 2) ^ 3 * coeff (N + 2) G := by
    rw [show N + 3 = N + 2 + 1 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta, coeff_theta]
    push_cast
    ring
  have s0 : coeff (N + 3) (X ^ 0 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s1 : coeff (N + 3) (X ^ 1 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s2 : coeff (N + 3) (X ^ 2 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [map_add, map_sub, coeff_C_mul, e0_0, e1_0, e0_1, e1_1, e0_2, e1_2, e0_3, e1_3, s0, s1, s2, map_zero, mul_zero, sub_zero, add_zero] at h
  linear_combination h

end OMA.P141771

theorem OMA.solution : type_of% @OMA.S_oeis_a141771.main := by
  intro S G hS _ hG n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 3 := ⟨n - 3, by omega⟩
  have h := OMA.P141771.hrec S G hS hG N
  have t1 : N + 3 - 1 = N + 2 := by omega
  simp only [t1]
  push_cast
  linear_combination (((N : ℚ) + 3) ^ 3 - 5 * ((N : ℚ) + 3) ^ 2 + 38 * ((N : ℚ) + 3) - 250) * h
