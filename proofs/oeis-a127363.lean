import OMAStatements.S_oeis_a127363
import Mathlib

namespace OMA.P127363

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

lemma dl1 : derivative ℚ (-16 * X - 68 * X ^ 2 + 64 * X ^ 3 + 272 * X ^ 4 : PowerSeries ℚ) = -16 - 136 * X + 192 * X ^ 2 + 1088 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl2 : derivative ℚ (-6 * X + 24 * X ^ 3 : PowerSeries ℚ) = -6 + 72 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl3 : derivative ℚ (1 - 4 * X ^ 2 : PowerSeries ℚ) = -8 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl4 : derivative ℚ (-10 * X - 20 * X ^ 2 : PowerSeries ℚ) = -10 - 40 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma hS' (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 4 * X ^ 2) (hG : 2 * S * (X + 2 - 2 * S) * G = 2 * X + 1 - S) : S ^ 2 = 1 - 4 * X ^ 2 := by
  linear_combination hS

lemma hG' (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 4 * X ^ 2) (hG : 2 * S * (X + 2 - 2 * S) * G = 2 * X + 1 - S) : (-16 * X - 68 * X ^ 2 + 64 * X ^ 3 + 272 * X ^ 4) * G = (-6 * X + 24 * X ^ 3) + (-10 * X - 20 * X ^ 2) * S := by
  linear_combination (-4 - 4 * S - 2 * X * S + 16 * X ^ 2) * hG + (4 - 16 * S * G + 2 * X + 16 * X * G - 8 * X * S * G + 68 * X ^ 2 * G) * hS

lemma hODE (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 4 * X ^ 2) (hG : 2 * S * (X + 2 - 2 * S) * G = 2 * X + 1 - S) : (720 * X ^ 2 - 1280 * X ^ 3 - 13760 * X ^ 4 - 5760 * X ^ 5 + 43520 * X ^ 6 + 43520 * X ^ 7) * G + (320 * X ^ 2 + 2000 * X ^ 3 + 160 * X ^ 4 - 16000 * X ^ 5 - 16640 * X ^ 6 + 32000 * X ^ 7 + 43520 * X ^ 8) * derivative ℚ G = -240 * X ^ 2 - 480 * X ^ 3 + 960 * X ^ 4 + 1920 * X ^ 5 := by
  have h := ode S (1 - 4 * X ^ 2) (-16 * X - 68 * X ^ 2 + 64 * X ^ 3 + 272 * X ^ 4) (-6 * X + 24 * X ^ 3) (-10 * X - 20 * X ^ 2) G (hS' S G hS hG) (hG' S G hS hG)
  simp only [dl1, dl2, dl3, dl4] at h
  linear_combination h

lemma hu : (-80 - 160 * X + 320 * X ^ 2 + 640 * X ^ 3 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma hT (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 4 * X ^ 2) (hG : 2 * S * (X + 2 - 2 * S) * G = 2 * X + 1 - S) : (9 * X - 34 * X ^ 2 - 68 * X ^ 3) * G + (4 * X + 17 * X ^ 2 - 16 * X ^ 3 - 68 * X ^ 4) * derivative ℚ G - (-3 * X) = 0 := by
  have h0 := hODE S G hS hG
  have hc : (X ^ 1 * (-80 - 160 * X + 320 * X ^ 2 + 640 * X ^ 3) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu
  have hm : (X ^ 1 * (-80 - 160 * X + 320 * X ^ 2 + 640 * X ^ 3)) * ((9 * X - 34 * X ^ 2 - 68 * X ^ 3) * G + (4 * X + 17 * X ^ 2 - 16 * X ^ 3 - 68 * X ^ 4) * derivative ℚ G - (-3 * X)) = 0 := by
    linear_combination (-1) * h0
  exact (mul_eq_zero.mp hm).resolve_left hc

lemma hTC (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 4 * X ^ 2) (hG : 2 * S * (X + 2 - 2 * S) * G = 2 * X + 1 - S) : C (9 : ℚ) * (X ^ 1 * (G)) + C (-34 : ℚ) * (X ^ 2 * (G)) + C (-68 : ℚ) * (X ^ 3 * (G)) + C (4 : ℚ) * (X ^ 0 * (X * derivative ℚ G)) + C (17 : ℚ) * (X ^ 1 * (X * derivative ℚ G)) + C (-16 : ℚ) * (X ^ 2 * (X * derivative ℚ G)) + C (-68 : ℚ) * (X ^ 3 * (X * derivative ℚ G)) - (C (-3 : ℚ) * X ^ 1) = 0 := by
  have h := hT S G hS hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h

lemma hrec (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 4 * X ^ 2) (hG : 2 * S * (X + 2 - 2 * S) * G = 2 * X + 1 - S) (N : ℕ) : ((4) * ((N : ℚ) + 3) ^ 1) * coeff (N + 3) G + ((-8) * ((N : ℚ) + 3) ^ 0 + (17) * ((N : ℚ) + 3) ^ 1) * coeff (N + 2) G + ((-2) * ((N : ℚ) + 3) ^ 0 + (-16) * ((N : ℚ) + 3) ^ 1) * coeff (N + 1) G + ((136) * ((N : ℚ) + 3) ^ 0 + (-68) * ((N : ℚ) + 3) ^ 1) * coeff (N + 0) G = 0 := by
  have h := congrArg (coeff (N + 3)) (hTC S G hS hG)
  have e1_0 : coeff (N + 3) (X ^ 1 * (G)) = ((N : ℚ) + 2) ^ 0 * coeff (N + 2) G := by
    rw [show N + 3 = N + 2 + 1 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e2_0 : coeff (N + 3) (X ^ 2 * (G)) = ((N : ℚ) + 1) ^ 0 * coeff (N + 1) G := by
    rw [show N + 3 = N + 1 + 2 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e3_0 : coeff (N + 3) (X ^ 3 * (G)) = ((N : ℚ) + 0) ^ 0 * coeff (N + 0) G := by
    rw [show N + 3 = N + 0 + 3 from rfl, coeff_X_pow_mul]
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
  have e2_1 : coeff (N + 3) (X ^ 2 * (X * derivative ℚ G)) = ((N : ℚ) + 1) ^ 1 * coeff (N + 1) G := by
    rw [show N + 3 = N + 1 + 2 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e3_1 : coeff (N + 3) (X ^ 3 * (X * derivative ℚ G)) = ((N : ℚ) + 0) ^ 1 * coeff (N + 0) G := by
    rw [show N + 3 = N + 0 + 3 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have s1 : coeff (N + 3) (X ^ 1 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [map_add, map_sub, coeff_C_mul, e1_0, e2_0, e3_0, e0_1, e1_1, e2_1, e3_1, s1, map_zero, mul_zero, sub_zero, add_zero] at h
  linear_combination h

end OMA.P127363

theorem OMA.solution : type_of% @OMA.S_oeis_a127363.main := by
  intro S G hS _ hG n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 3 := ⟨n - 3, by omega⟩
  have h := OMA.P127363.hrec S G hS hG N
  have t1 : N + 3 - 1 = N + 2 := by omega
  have t2 : N + 3 - 2 = N + 1 := by omega
  have t3 : N + 3 - 3 = N + 0 := by omega
  simp only [t1, t2, t3]
  push_cast
  linear_combination h
