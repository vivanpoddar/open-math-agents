import OMAStatements.S_oeis_a189053
import Mathlib

namespace OMA.P189053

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

lemma dl1 : derivative ℚ (-1 + 13 * X ^ 2 - 56 * X ^ 4 + 80 * X ^ 6 : PowerSeries ℚ) = 26 * X - 224 * X ^ 3 + 480 * X ^ 5 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl2 : derivative ℚ (-X + 4 * X ^ 3 : PowerSeries ℚ) = -1 + 12 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl3 : derivative ℚ (1 - 4 * X ^ 2 : PowerSeries ℚ) = -8 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dl4 : derivative ℚ (-1 + 4 * X ^ 2 : PowerSeries ℚ) = 8 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, map_mul, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma hS' (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 4 * X ^ 2) (hG : G * ((1 - 4 * X ^ 2) * (S - X)) = 1) : S ^ 2 = 1 - 4 * X ^ 2 := by
  linear_combination hS

lemma hG' (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 4 * X ^ 2) (hG : G * ((1 - 4 * X ^ 2) * (S - X)) = 1) : (-1 + 13 * X ^ 2 - 56 * X ^ 4 + 80 * X ^ 6) * G = (-X + 4 * X ^ 3) + (-1 + 4 * X ^ 2) * S := by
  linear_combination (-S - X + 4 * X ^ 2 * S + 4 * X ^ 3) * hG + (G - 8 * X ^ 2 * G + 16 * X ^ 4 * G) * hS

lemma hODE (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 4 * X ^ 2) (hG : G * ((1 - 4 * X ^ 2) * (S - X)) = 1) : (-28 * X + 456 * X ^ 3 - 2784 * X ^ 5 + 7552 * X ^ 7 - 7680 * X ^ 9) * G + (2 - 42 * X ^ 2 + 352 * X ^ 4 - 1472 * X ^ 6 + 3072 * X ^ 8 - 2560 * X ^ 10) * derivative ℚ G = 2 - 16 * X ^ 2 + 32 * X ^ 4 := by
  have h := ode S (1 - 4 * X ^ 2) (-1 + 13 * X ^ 2 - 56 * X ^ 4 + 80 * X ^ 6) (-X + 4 * X ^ 3) (-1 + 4 * X ^ 2) G (hS' S G hS hG) (hG' S G hS hG)
  simp only [dl1, dl2, dl3, dl4] at h
  linear_combination h

lemma hu : (2 - 16 * X ^ 2 + 32 * X ^ 4 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma hT (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 4 * X ^ 2) (hG : G * ((1 - 4 * X ^ 2) * (S - X)) = 1) : (-14 * X ^ 2 - 14 * X ^ 3 + 116 * X ^ 4 + 116 * X ^ 5 - 240 * X ^ 6 - 240 * X ^ 7) * G + (X + X ^ 2 - 13 * X ^ 3 - 13 * X ^ 4 + 56 * X ^ 5 + 56 * X ^ 6 - 80 * X ^ 7 - 80 * X ^ 8) * derivative ℚ G - (X + X ^ 2) = 0 := by
  have h0 := hODE S G hS hG
  have hc : (X ^ 0 * (2 - 16 * X ^ 2 + 32 * X ^ 4) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu
  have hm : (X ^ 0 * (2 - 16 * X ^ 2 + 32 * X ^ 4)) * ((-14 * X ^ 2 - 14 * X ^ 3 + 116 * X ^ 4 + 116 * X ^ 5 - 240 * X ^ 6 - 240 * X ^ 7) * G + (X + X ^ 2 - 13 * X ^ 3 - 13 * X ^ 4 + 56 * X ^ 5 + 56 * X ^ 6 - 80 * X ^ 7 - 80 * X ^ 8) * derivative ℚ G - (X + X ^ 2)) = 0 := by
    linear_combination (X + X ^ 2) * h0
  exact (mul_eq_zero.mp hm).resolve_left hc

lemma hTC (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 4 * X ^ 2) (hG : G * ((1 - 4 * X ^ 2) * (S - X)) = 1) : C (-14 : ℚ) * (X ^ 2 * (G)) + C (-14 : ℚ) * (X ^ 3 * (G)) + C (116 : ℚ) * (X ^ 4 * (G)) + C (116 : ℚ) * (X ^ 5 * (G)) + C (-240 : ℚ) * (X ^ 6 * (G)) + C (-240 : ℚ) * (X ^ 7 * (G)) + C (1 : ℚ) * (X ^ 0 * (X * derivative ℚ G)) + C (1 : ℚ) * (X ^ 1 * (X * derivative ℚ G)) + C (-13 : ℚ) * (X ^ 2 * (X * derivative ℚ G)) + C (-13 : ℚ) * (X ^ 3 * (X * derivative ℚ G)) + C (56 : ℚ) * (X ^ 4 * (X * derivative ℚ G)) + C (56 : ℚ) * (X ^ 5 * (X * derivative ℚ G)) + C (-80 : ℚ) * (X ^ 6 * (X * derivative ℚ G)) + C (-80 : ℚ) * (X ^ 7 * (X * derivative ℚ G)) - (C (1 : ℚ) * X ^ 1 + C (1 : ℚ) * X ^ 2) = 0 := by
  have h := hT S G hS hG
  simp only [map_ofNat, map_neg, map_one, map_zero]
  linear_combination h

lemma hrec (S G : PowerSeries ℚ) (hS : S ^ 2 = 1 - 4 * X ^ 2) (hG : G * ((1 - 4 * X ^ 2) * (S - X)) = 1) (N : ℕ) : ((1) * ((N : ℚ) + 7) ^ 1) * coeff (N + 7) G + ((-1) * ((N : ℚ) + 7) ^ 0 + (1) * ((N : ℚ) + 7) ^ 1) * coeff (N + 6) G + ((12) * ((N : ℚ) + 7) ^ 0 + (-13) * ((N : ℚ) + 7) ^ 1) * coeff (N + 5) G + ((25) * ((N : ℚ) + 7) ^ 0 + (-13) * ((N : ℚ) + 7) ^ 1) * coeff (N + 4) G + ((-108) * ((N : ℚ) + 7) ^ 0 + (56) * ((N : ℚ) + 7) ^ 1) * coeff (N + 3) G + ((-164) * ((N : ℚ) + 7) ^ 0 + (56) * ((N : ℚ) + 7) ^ 1) * coeff (N + 2) G + ((240) * ((N : ℚ) + 7) ^ 0 + (-80) * ((N : ℚ) + 7) ^ 1) * coeff (N + 1) G + ((320) * ((N : ℚ) + 7) ^ 0 + (-80) * ((N : ℚ) + 7) ^ 1) * coeff (N + 0) G = 0 := by
  have h := congrArg (coeff (N + 7)) (hTC S G hS hG)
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
  have s1 : coeff (N + 7) (X ^ 1 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s2 : coeff (N + 7) (X ^ 2 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [map_add, map_sub, coeff_C_mul, e2_0, e3_0, e4_0, e5_0, e6_0, e7_0, e0_1, e1_1, e2_1, e3_1, e4_1, e5_1, e6_1, e7_1, s1, s2, map_zero, mul_zero, sub_zero, add_zero] at h
  linear_combination h

end OMA.P189053

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a189053.main := by
  intro S U G hS _ hU hG0 n hn
  have dS := congrArg (derivative ℚ) hS
  have dU := congrArg (derivative ℚ) hU
  simp only [map_sub, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, OMA.P189053.dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one] at dS dU
  have h2 : (2 : ℚ⟦X⟧) * (derivative ℚ U * (1 - 4 * X ^ 2) * S - 1) = 0 := by
    linear_combination (2 * (1 - derivative ℚ U * S)) * hS - (U * S) * dS + (8 * X) * hU
      + (2 * S ^ 2) * dU
  have two_ne : (2 : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have h' := congrArg constantCoeff h
    simp only [map_ofNat, map_zero] at h'
    norm_num at h'
  have hA : derivative ℚ U * (1 - 4 * X ^ 2) * S = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left two_ne)
  have hG : G * ((1 - 4 * X ^ 2) * (S - X)) = 1 := by
    linear_combination hA + ((1 - 4 * X ^ 2) * S) * hG0 + (G * (1 - 4 * X ^ 2)) * hU
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 7 := ⟨n - 7, by omega⟩
  have h := OMA.P189053.hrec S G hS hG N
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
