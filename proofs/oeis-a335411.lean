import OMAStatements.S_oeis_a335411
import Mathlib

open PowerSeries OMA.S_oeis_a335411 in
theorem OMA.solution : type_of% @OMA.S_oeis_a335411.main := by
  have hQ : ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 - X + X ^ 2 - X ^ 3 + X ^ 4) *
      (1 + X + X ^ 2 + X ^ 3 + X ^ 4) : PowerSeries ℤ) =
      1 - X ^ 1 - X ^ 2 + X ^ 3 - X ^ 10 + X ^ 11 + X ^ 12 - X ^ 13 := by ring
  have hP : (X * (3 + 4 * X + 11 * X ^ 2 + 24 * X ^ 4 + 24 * X ^ 6 + 24 * X ^ 8 - 24 * X ^ 9 +
      45 * X ^ 10 + 20 * X ^ 11 - 11 * X ^ 12) : PowerSeries ℤ) =
      C 3 * X ^ 1 + C 4 * X ^ 2 + C 11 * X ^ 3 + C 24 * X ^ 5 + C 24 * X ^ 7 + C 24 * X ^ 9 -
        C 24 * X ^ 10 + C 45 * X ^ 11 + C 20 * X ^ 12 - C 11 * X ^ 13 := by
    simp only [map_ofNat]; ring
  rw [hQ, hP]
  ext m
  simp only [map_sub, map_add, coeff_C_mul_X_pow]
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, coeff_mul_X_pow', coeff_mk]
  rcases lt_or_ge m 14 with hm | hm
  · interval_cases m <;> decide
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 14 := ⟨m - 14, by omega⟩
    have e1 : n + 14 - 1 = n + 13 := by omega
    have e2 : n + 14 - 2 = n + 12 := by omega
    have e3 : n + 14 - 3 = n + 11 := by omega
    have e10 : n + 14 - 10 = n + 4 := by omega
    have e11 : n + 14 - 11 = n + 3 := by omega
    have e12 : n + 14 - 12 = n + 2 := by omega
    have e13 : n + 14 - 13 = n + 1 := by omega
    simp only [e1, e2, e3, e10, e11, e12, e13, show 1 ≤ n + 14 by omega, show 2 ≤ n + 14 by omega,
      show 3 ≤ n + 14 by omega, show 10 ≤ n + 14 by omega, show 11 ≤ n + 14 by omega,
      show 12 ≤ n + 14 by omega, show 13 ≤ n + 14 by omega, if_true,
      show n + 14 ≠ 1 by omega, show n + 14 ≠ 2 by omega, show n + 14 ≠ 3 by omega,
      show n + 14 ≠ 5 by omega, show n + 14 ≠ 7 by omega, show n + 14 ≠ 9 by omega,
      show n + 14 ≠ 10 by omega, show n + 14 ≠ 11 by omega, show n + 14 ≠ 12 by omega,
      show n + 14 ≠ 13 by omega, if_false]
    rw [a]
    ring
