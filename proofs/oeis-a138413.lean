import OMAStatements.S_oeis_a138413
import Mathlib

namespace OMA.P138413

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

lemma dl1 : derivative ℚ (8 + 4 * X : PowerSeries ℚ) = 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl2 : derivative ℚ (2 + 4 * X : PowerSeries ℚ) = 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl3 : derivative ℚ (1 - 4 * X : PowerSeries ℚ) = -4 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl4 : derivative ℚ (-2 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma hS' (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 4 * X) (hG : G * (3 - S) = 1 - S) : S ^ 2 = 1 - 4 * X := by
  linear_combination hS

lemma hG' (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 4 * X) (hG : G * (3 - S) = 1 - S) : (8 + 4 * X) * G = (2 + 4 * X) + (-2) * S := by
  linear_combination (3 + S) * hG + (-1 + G) * hS

lemma hODE (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 4 * X) (hG : G * (3 - S) = 1 - S) : (-80 + 32 * X) * G + (-32 + 112 * X + 64 * X ^ 2) * derivative ℚ G = -32 + 32 * X := by
  have h := ode S (1 - 4 * X) (8 + 4 * X) (2 + 4 * X) (-2) G (hS' S G hS hG) (hG' S G hS hG)
  simp only [dl1, dl2, dl3, dl4] at h
  linear_combination h

lemma hu : (16 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma hT (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 4 * X) (hG : G * (3 - S) = 1 - S) : (5 * X - 2 * X ^ 2) * G + (2 * X - 7 * X ^ 2 - 4 * X ^ 3) * derivative ℚ G - (2 * X - 2 * X ^ 2) = 0 := by
  have h0 := hODE S G hS hG
  have hc : (X ^ 0 * (16) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu
  have hm : (X ^ 0 * (16)) * ((5 * X - 2 * X ^ 2) * G + (2 * X - 7 * X ^ 2 - 4 * X ^ 3) * derivative ℚ G - (2 * X - 2 * X ^ 2)) = 0 := by
    linear_combination (-X) * h0
  exact (mul_eq_zero.mp hm).resolve_left hc

lemma hTC (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 4 * X) (hG : G * (3 - S) = 1 - S) : C (5 : ℚ) * (X ^ 1 * (G)) + C (-2 : ℚ) * (X ^ 2 * (G)) + C (2 : ℚ) * (X ^ 0 * (X * derivative ℚ G)) + C (-7 : ℚ) * (X ^ 1 * (X * derivative ℚ G)) + C (-4 : ℚ) * (X ^ 2 * (X * derivative ℚ G)) - (C (2 : ℚ) * X ^ 1 + C (-2 : ℚ) * X ^ 2) = 0 := by
  have h := hT S G hS hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h

lemma hrec (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 4 * X) (hG : G * (3 - S) = 1 - S) (N : ℕ) : ((2) * ((N : ℚ) + 3) ^ 1) * coeff (N + 3) G + ((12) * ((N : ℚ) + 3) ^ 0 + (-7) * ((N : ℚ) + 3) ^ 1) * coeff (N + 2) G + ((6) * ((N : ℚ) + 3) ^ 0 + (-4) * ((N : ℚ) + 3) ^ 1) * coeff (N + 1) G = 0 := by
  have h := congrArg (coeff (N + 3)) (hTC S G hS hG)
  have e1_0 : coeff (N + 3) (X ^ 1 * (G)) = ((N : ℚ) + 2) ^ 0 * coeff (N + 2) G := by
    rw [show N + 3 = N + 2 + 1 from rfl, coeff_X_pow_mul]
    push_cast
    ring
  have e2_0 : coeff (N + 3) (X ^ 2 * (G)) = ((N : ℚ) + 1) ^ 0 * coeff (N + 1) G := by
    rw [show N + 3 = N + 1 + 2 from rfl, coeff_X_pow_mul]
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
  have s1 : coeff (N + 3) (X ^ 1 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s2 : coeff (N + 3) (X ^ 2 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [map_add, map_sub, coeff_C_mul, e1_0, e2_0, e0_1, e1_1, e2_1, s1, s2, map_zero, mul_zero, sub_zero, add_zero] at h
  linear_combination h

end OMA.P138413

theorem OMA.solution : type_of% @OMA.S_oeis_a138413.main := by
  intro S F hS _ hG n hn
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 3 := ⟨n - 3, by omega⟩
  have hA := OMA.P138413.hrec S F hS hG (2 * M + 3)
  have hB := OMA.P138413.hrec S F hS hG (2 * M + 2)
  have hC := OMA.P138413.hrec S F hS hG (2 * M + 1)
  have t0 : 2 * (M + 3) = 2 * M + 6 := by ring
  have t1 : 2 * (M + 3 - 1) = 2 * M + 4 := by omega
  have t2 : 2 * (M + 3 - 2) = 2 * M + 2 := by omega
  rw [t0, t1, t2]
  have i1 : 2 * M + 3 + 3 = 2 * M + 6 := by omega
  have i2 : 2 * M + 3 + 2 = 2 * M + 5 := by omega
  have i3 : 2 * M + 3 + 1 = 2 * M + 4 := by omega
  have i4 : 2 * M + 2 + 3 = 2 * M + 5 := by omega
  have i5 : 2 * M + 2 + 2 = 2 * M + 4 := by omega
  have i6 : 2 * M + 2 + 1 = 2 * M + 3 := by omega
  have i7 : 2 * M + 1 + 3 = 2 * M + 4 := by omega
  have i8 : 2 * M + 1 + 2 = 2 * M + 3 := by omega
  have i9 : 2 * M + 1 + 1 = 2 * M + 2 := by omega
  simp only [i1, i2, i3] at hA
  simp only [i4, i5, i6] at hB
  simp only [i7, i8, i9] at hC
  push_cast at hA hB hC ⊢
  linear_combination ((2 * ((M : ℚ) + 3) - 1) * (7 * ((M : ℚ) + 3) - 13)) * hA
    + ((7 * ((M : ℚ) + 3) - 6) * (7 * ((M : ℚ) + 3) - 13)) * hB
    - ((4 * ((M : ℚ) + 3) - 5) * (7 * ((M : ℚ) + 3) - 6)) * hC
