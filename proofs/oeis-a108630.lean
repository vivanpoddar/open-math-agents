import OMAStatements.S_oeis_a108630
import Mathlib

namespace OMA.P108630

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

lemma dl1 : derivative ℚ (2 + 2 * X + 2 * X ^ 2 : PowerSeries ℚ) = 2 + 4 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl2 : derivative ℚ (1 + X : PowerSeries ℚ) = 1 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl3 : derivative ℚ (1 - 2 * X - 7 * X ^ 2 - 8 * X ^ 3 - 4 * X ^ 4 : PowerSeries ℚ) = -2 - 14 * X - 24 * X ^ 2 - 16 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl4 : derivative ℚ (-1 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma hS' (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 2 * X - 7 * X ^ 2 - 8 * X ^ 3 - 4 * X ^ 4) (hG : 2 * (1 + X + X ^ 2) * G = 1 + X - S) : S ^ 2 = 1 - 2 * X - 7 * X ^ 2 - 8 * X ^ 3 - 4 * X ^ 4 := by
  linear_combination hS

lemma hG' (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 2 * X - 7 * X ^ 2 - 8 * X ^ 3 - 4 * X ^ 4) (hG : 2 * (1 + X + X ^ 2) * G = 1 + X - S) : (2 + 2 * X + 2 * X ^ 2) * G = (1 + X) + (-1) * S := by
  linear_combination (1) * hG + (0) * hS

lemma hODE (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 2 * X - 7 * X ^ 2 - 8 * X ^ 3 - 4 * X ^ 4) (hG : 2 * (1 + X + X ^ 2) * G = 1 + X - S) : (-8 - 32 * X - 36 * X ^ 2 - 20 * X ^ 3) * G + (-4 + 4 * X + 32 * X ^ 2 + 68 * X ^ 3 + 76 * X ^ 4 + 48 * X ^ 5 + 16 * X ^ 6) * derivative ℚ G = -4 - 12 * X - 24 * X ^ 2 - 24 * X ^ 3 - 8 * X ^ 4 := by
  have h := ode S (1 - 2 * X - 7 * X ^ 2 - 8 * X ^ 3 - 4 * X ^ 4) (2 + 2 * X + 2 * X ^ 2) (1 + X) (-1) G (hS' S G hS hG) (hG' S G hS hG)
  simp only [dl1, dl2, dl3, dl4] at h
  linear_combination h

lemma hu : (4 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma hT (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 2 * X - 7 * X ^ 2 - 8 * X ^ 3 - 4 * X ^ 4) (hG : 2 * (1 + X + X ^ 2) * G = 1 + X - S) : (2 * X + 8 * X ^ 2 + 9 * X ^ 3 + 5 * X ^ 4) * G + (X - X ^ 2 - 8 * X ^ 3 - 17 * X ^ 4 - 19 * X ^ 5 - 12 * X ^ 6 - 4 * X ^ 7) * derivative ℚ G - (X + 3 * X ^ 2 + 6 * X ^ 3 + 6 * X ^ 4 + 2 * X ^ 5) = 0 := by
  have h0 := hODE S G hS hG
  have hc : (X ^ 0 * (4) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu
  have hm : (X ^ 0 * (4)) * ((2 * X + 8 * X ^ 2 + 9 * X ^ 3 + 5 * X ^ 4) * G + (X - X ^ 2 - 8 * X ^ 3 - 17 * X ^ 4 - 19 * X ^ 5 - 12 * X ^ 6 - 4 * X ^ 7) * derivative ℚ G - (X + 3 * X ^ 2 + 6 * X ^ 3 + 6 * X ^ 4 + 2 * X ^ 5)) = 0 := by
    linear_combination (-X) * h0
  exact (mul_eq_zero.mp hm).resolve_left hc

lemma hTC (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 2 * X - 7 * X ^ 2 - 8 * X ^ 3 - 4 * X ^ 4) (hG : 2 * (1 + X + X ^ 2) * G = 1 + X - S) : C (2 : ℚ) * (X ^ 1 * (G)) + C (8 : ℚ) * (X ^ 2 * (G)) + C (9 : ℚ) * (X ^ 3 * (G)) + C (5 : ℚ) * (X ^ 4 * (G)) + C (1 : ℚ) * (X ^ 0 * (X * derivative ℚ G)) + C (-1 : ℚ) * (X ^ 1 * (X * derivative ℚ G)) + C (-8 : ℚ) * (X ^ 2 * (X * derivative ℚ G)) + C (-17 : ℚ) * (X ^ 3 * (X * derivative ℚ G)) + C (-19 : ℚ) * (X ^ 4 * (X * derivative ℚ G)) + C (-12 : ℚ) * (X ^ 5 * (X * derivative ℚ G)) + C (-4 : ℚ) * (X ^ 6 * (X * derivative ℚ G)) - (C (1 : ℚ) * X ^ 1 + C (3 : ℚ) * X ^ 2 + C (6 : ℚ) * X ^ 3 + C (6 : ℚ) * X ^ 4 + C (2 : ℚ) * X ^ 5) = 0 := by
  have h := hT S G hS hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h

lemma hrec (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 2 * X - 7 * X ^ 2 - 8 * X ^ 3 - 4 * X ^ 4) (hG : 2 * (1 + X + X ^ 2) * G = 1 + X - S) (N : ℕ) : ((1) * ((N : ℚ) + 7) ^ 1) * coeff (N + 7) G + ((3) * ((N : ℚ) + 7) ^ 0 + (-1) * ((N : ℚ) + 7) ^ 1) * coeff (N + 6) G + ((24) * ((N : ℚ) + 7) ^ 0 + (-8) * ((N : ℚ) + 7) ^ 1) * coeff (N + 5) G + ((60) * ((N : ℚ) + 7) ^ 0 + (-17) * ((N : ℚ) + 7) ^ 1) * coeff (N + 4) G + ((81) * ((N : ℚ) + 7) ^ 0 + (-19) * ((N : ℚ) + 7) ^ 1) * coeff (N + 3) G + ((60) * ((N : ℚ) + 7) ^ 0 + (-12) * ((N : ℚ) + 7) ^ 1) * coeff (N + 2) G + ((24) * ((N : ℚ) + 7) ^ 0 + (-4) * ((N : ℚ) + 7) ^ 1) * coeff (N + 1) G = 0 := by
  have h := congrArg (coeff (N + 7)) (hTC S G hS hG)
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
  have s1 : coeff (N + 7) (X ^ 1 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s2 : coeff (N + 7) (X ^ 2 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s3 : coeff (N + 7) (X ^ 3 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s4 : coeff (N + 7) (X ^ 4 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s5 : coeff (N + 7) (X ^ 5 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [map_add, map_sub, coeff_C_mul, e1_0, e2_0, e3_0, e4_0, e0_1, e1_1, e2_1, e3_1, e4_1, e5_1, e6_1, s1, s2, s3, s4, s5, map_zero, mul_zero, sub_zero, add_zero] at h
  linear_combination h

end OMA.P108630

theorem OMA.solution : type_of% @OMA.S_oeis_a108630.main := by
  intro S G hS _ hG n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 7 := ⟨n - 7, by omega⟩
  have h := OMA.P108630.hrec S G hS hG N
  have t1 : N + 7 - 1 = N + 6 := by omega
  have t2 : N + 7 - 2 = N + 5 := by omega
  have t3 : N + 7 - 3 = N + 4 := by omega
  have t4 : N + 7 - 4 = N + 3 := by omega
  have t5 : N + 7 - 5 = N + 2 := by omega
  have t6 : N + 7 - 6 = N + 1 := by omega
  simp only [t1, t2, t3, t4, t5, t6]
  push_cast
  linear_combination h
