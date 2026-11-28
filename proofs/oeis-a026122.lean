import OMAStatements.S_oeis_a026122
import Mathlib

namespace OMA.P026122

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

lemma dl1 : derivative ℚ (4 * X ^ 4 : PowerSeries ℚ) = 16 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl2 : derivative ℚ (2 - 8 * X + 8 * X ^ 2 - 6 * X ^ 4 : PowerSeries ℚ) = -8 + 16 * X - 24 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl3 : derivative ℚ (1 - 2 * X - 3 * X ^ 2 : PowerSeries ℚ) = -2 - 6 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl4 : derivative ℚ (-2 + 6 * X - 6 * X ^ 2 + 2 * X ^ 3 : PowerSeries ℚ) = 6 - 12 * X + 6 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma hS' (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hG : 4 * X ^ 4 * (G + 1) = (1 - X) ^ 2 * (1 - X - S) ^ 2) : S ^ 2 = 1 - 2 * X - 3 * X ^ 2 := by
  linear_combination hS

lemma hG' (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hG : 4 * X ^ 4 * (G + 1) = (1 - X) ^ 2 * (1 - X - S) ^ 2) : (4 * X ^ 4) * G = (2 - 8 * X + 8 * X ^ 2 - 6 * X ^ 4) + (-2 + 6 * X - 6 * X ^ 2 + 2 * X ^ 3) * S := by
  linear_combination (1) * hG + (1 - 2 * X + X ^ 2) * hS

lemma hODE (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hG : 4 * X ^ 4 * (G + 1) = (1 - X) ^ 2 * (1 - X - S) ^ 2) : (-64 * X ^ 3 + 256 * X ^ 4 - 192 * X ^ 5 - 128 * X ^ 6 + 128 * X ^ 7) * G + (-16 * X ^ 4 + 80 * X ^ 5 - 96 * X ^ 6 - 32 * X ^ 7 + 112 * X ^ 8 - 48 * X ^ 9) * derivative ℚ G = -192 * X ^ 5 + 384 * X ^ 6 - 192 * X ^ 7 := by
  have h := ode S (1 - 2 * X - 3 * X ^ 2) (4 * X ^ 4) (2 - 8 * X + 8 * X ^ 2 - 6 * X ^ 4) (-2 + 6 * X - 6 * X ^ 2 + 2 * X ^ 3) G (hS' S G hS hG) (hG' S G hS hG)
  simp only [dl1, dl2, dl3, dl4] at h
  linear_combination h

lemma hu : (16 - 32 * X + 16 * X ^ 2 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma hT (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hG : 4 * X ^ 4 * (G + 1) = (1 - X) ^ 2 * (1 - X - S) ^ 2) : (4 - 8 * X - 8 * X ^ 2) * G + (X - 3 * X ^ 2 - X ^ 3 + 3 * X ^ 4) * derivative ℚ G - (12 * X ^ 2) = 0 := by
  have h0 := hODE S G hS hG
  have hc : (X ^ 3 * (16 - 32 * X + 16 * X ^ 2) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu
  have hm : (X ^ 3 * (16 - 32 * X + 16 * X ^ 2)) * ((4 - 8 * X - 8 * X ^ 2) * G + (X - 3 * X ^ 2 - X ^ 3 + 3 * X ^ 4) * derivative ℚ G - (12 * X ^ 2)) = 0 := by
    linear_combination (-1) * h0
  exact (mul_eq_zero.mp hm).resolve_left hc

lemma hTC (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hG : 4 * X ^ 4 * (G + 1) = (1 - X) ^ 2 * (1 - X - S) ^ 2) : C (4 : ℚ) * (X ^ 0 * (G)) + C (-8 : ℚ) * (X ^ 1 * (G)) + C (-8 : ℚ) * (X ^ 2 * (G)) + C (1 : ℚ) * (X ^ 0 * (X * derivative ℚ G)) + C (-3 : ℚ) * (X ^ 1 * (X * derivative ℚ G)) + C (-1 : ℚ) * (X ^ 2 * (X * derivative ℚ G)) + C (3 : ℚ) * (X ^ 3 * (X * derivative ℚ G)) - (C (12 : ℚ) * X ^ 2) = 0 := by
  have h := hT S G hS hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h

lemma hrec (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hG : 4 * X ^ 4 * (G + 1) = (1 - X) ^ 2 * (1 - X - S) ^ 2) (N : ℕ) : ((4) * ((N : ℚ) + 5) ^ 0 + (1) * ((N : ℚ) + 5) ^ 1) * coeff (N + 5) G + ((-5) * ((N : ℚ) + 5) ^ 0 + (-3) * ((N : ℚ) + 5) ^ 1) * coeff (N + 4) G + ((-6) * ((N : ℚ) + 5) ^ 0 + (-1) * ((N : ℚ) + 5) ^ 1) * coeff (N + 3) G + ((-9) * ((N : ℚ) + 5) ^ 0 + (3) * ((N : ℚ) + 5) ^ 1) * coeff (N + 2) G = 0 := by
  have h := congrArg (coeff (N + 5)) (hTC S G hS hG)
  have e0_0 : coeff (N + 5) (X ^ 0 * (G)) = ((N : ℚ) + 5) ^ 0 * coeff (N + 5) G := by
    rw [show N + 5 = N + 5 + 0 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e1_0 : coeff (N + 5) (X ^ 1 * (G)) = ((N : ℚ) + 4) ^ 0 * coeff (N + 4) G := by
    rw [show N + 5 = N + 4 + 1 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e2_0 : coeff (N + 5) (X ^ 2 * (G)) = ((N : ℚ) + 3) ^ 0 * coeff (N + 3) G := by
    rw [show N + 5 = N + 3 + 2 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e0_1 : coeff (N + 5) (X ^ 0 * (X * derivative ℚ G)) = ((N : ℚ) + 5) ^ 1 * coeff (N + 5) G := by
    rw [show N + 5 = N + 5 + 0 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e1_1 : coeff (N + 5) (X ^ 1 * (X * derivative ℚ G)) = ((N : ℚ) + 4) ^ 1 * coeff (N + 4) G := by
    rw [show N + 5 = N + 4 + 1 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e2_1 : coeff (N + 5) (X ^ 2 * (X * derivative ℚ G)) = ((N : ℚ) + 3) ^ 1 * coeff (N + 3) G := by
    rw [show N + 5 = N + 3 + 2 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e3_1 : coeff (N + 5) (X ^ 3 * (X * derivative ℚ G)) = ((N : ℚ) + 2) ^ 1 * coeff (N + 2) G := by
    rw [show N + 5 = N + 2 + 3 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have s2 : coeff (N + 5) (X ^ 2 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [map_add, map_sub, coeff_C_mul, e0_0, e1_0, e2_0, e0_1, e1_1, e2_1, e3_1, s2, map_zero, mul_zero, sub_zero, add_zero] at h
  linear_combination h

end OMA.P026122

theorem OMA.solution : type_of% @OMA.S_oeis_a026122.main := by
  intro S G hS _ hG n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 5 := ⟨n - 5, by omega⟩
  have h := OMA.P026122.hrec S G hS hG N
  have t1 : N + 5 - 1 = N + 4 := by omega
  have t2 : N + 5 - 2 = N + 3 := by omega
  have t3 : N + 5 - 3 = N + 2 := by omega
  simp only [t1, t2, t3]
  push_cast
  linear_combination h
