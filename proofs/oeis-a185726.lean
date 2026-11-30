import OMAStatements.S_oeis_a185726
import Mathlib

open Polynomial

open OMA.S_oeis_a185726 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a185726.main) := by
  rintro ⟨F, D, S, hM, hD, hS⟩
  -- coefficients of S below 10 are those of 1 - X + 2 X^2
  have hexp : ((annihilator : PowerSeries ℚ)) * F =
      F - PowerSeries.C (4 : ℚ) * (PowerSeries.X ^ 1 * F) + PowerSeries.C (6 : ℚ) * (PowerSeries.X ^ 2 * F)
        - PowerSeries.C (4 : ℚ) * (PowerSeries.X ^ 3 * F) + PowerSeries.X ^ 4 * F := by
    unfold annihilator
    rw [show (PowerSeries.C (4 : ℚ)) = 4 from map_ofNat _ 4,
      show (PowerSeries.C (6 : ℚ)) = 6 from map_ofNat _ 6]
    push_cast
    ring
  have hcoef : ∀ k < 10, S.coeff k = ([1, -1, 2, 0, 0, 0, 0, 0, 0, 0] : List ℚ).getD k 0 := by
    intro k hk
    have h := congrArg (PowerSeries.coeff k) hS
    rw [Polynomial.coeff_coe] at h
    rw [← h, hexp]
    simp only [map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    interval_cases k <;> simp [hM _ (by norm_num : (0:ℕ) < 10), hM _ (by norm_num : (1:ℕ) < 10),
      hM _ (by norm_num : (2:ℕ) < 10), hM _ (by norm_num : (3:ℕ) < 10), hM _ (by norm_num : (4:ℕ) < 10),
      hM _ (by norm_num : (5:ℕ) < 10), hM _ (by norm_num : (6:ℕ) < 10), hM _ (by norm_num : (7:ℕ) < 10),
      hM _ (by norm_num : (8:ℕ) < 10), hM _ (by norm_num : (9:ℕ) < 10), rowData] <;> norm_num
  -- D * S = numerator * annihilator
  have hDS : D * S = annihilator * numerator := by
    apply Polynomial.coe_injective
    push_cast
    rw [← hS, ← hD]
    ring
  have hQ0 : annihilator * numerator ≠ 0 := by
    intro h
    have := congrArg (eval 2) h
    simp [annihilator, numerator] at this
    norm_num at this
  have hD0 : D ≠ 0 := by rintro rfl; rw [zero_mul] at hDS; exact hQ0 hDS.symm
  have hS0 : S ≠ 0 := by rintro rfl; rw [mul_zero] at hDS; exact hQ0 hDS.symm
  have hQdeg : (annihilator * numerator).natDegree ≤ 8 := by
    unfold annihilator numerator; compute_degree
  have hSdeg : S.natDegree ≤ 8 := by
    have := Polynomial.natDegree_mul hD0 hS0
    rw [hDS] at this
    omega
  have hSP : S = 1 - X + 2 * X ^ 2 := by
    ext k
    rcases Nat.lt_or_ge k 10 with hk | hk
    · rw [hcoef k hk]
      interval_cases k <;> simp [coeff_X, coeff_one, coeff_X_pow]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      have h0 : k ≠ 0 := by omega
      have h1 : ¬ (1 = k) := by omega
      have h2 : k ≠ 2 := by omega
      simp [coeff_X, coeff_one, coeff_X_pow, h0, h1, h2]
  rw [hSP] at hDS
  have hid : (128 : ℚ[X]) * (annihilator * numerator) =
      (1 - X + 2 * X ^ 2) * (217 - 202 * X + 132 * X ^ 2 + 24 * X ^ 3 - 240 * X ^ 4 + 224 * X ^ 5
        - 64 * X ^ 6) + (-89 - 93 * X) := by
    unfold annihilator numerator; ring
  have hE : (1 - X + 2 * X ^ 2 : ℚ[X]) * (128 * D - (217 - 202 * X + 132 * X ^ 2 + 24 * X ^ 3
      - 240 * X ^ 4 + 224 * X ^ 5 - 64 * X ^ 6)) = -89 - 93 * X := by
    linear_combination (128 : ℚ[X]) * hDS + hid
  set E := (128 * D - (217 - 202 * X + 132 * X ^ 2 + 24 * X ^ 3
      - 240 * X ^ 4 + 224 * X ^ 5 - 64 * X ^ 6) : ℚ[X]) with hEdef
  by_cases hE0 : E = 0
  · rw [hE0, mul_zero] at hE
    have := congrArg (eval 0) hE
    simp at this
  · have hP0 : (1 - X + 2 * X ^ 2 : ℚ[X]) ≠ 0 := by
      intro h; have := congrArg (eval 0) h; simp at this
    have h1 := Polynomial.natDegree_mul hP0 hE0
    rw [hE] at h1
    have hPd : (1 - X + 2 * X ^ 2 : ℚ[X]).natDegree = 2 := by compute_degree!
    have hRd : (-89 - 93 * X : ℚ[X]).natDegree ≤ 1 := by compute_degree
    omega
