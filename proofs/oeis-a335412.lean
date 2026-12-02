import OMAStatements.S_oeis_a335412
import Mathlib

open PowerSeries OMA.S_oeis_a335412 in
theorem OMA.solution : type_of% @OMA.S_oeis_a335412.main := by
  have hQ : ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 - X + X ^ 2 - X ^ 3 + X ^ 4) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4) : PowerSeries ℤ) = 1 - X ^ 1 - X ^ 2 + X ^ 3 - X ^ 10 + X ^ 11 + X ^ 12 - X ^ 13 := by ring
  have hP : (3 * X * (1 + 3 * X + 8 * X ^ 2 + 2 * X ^ 3 + 14 * X ^ 4 + 2 * X ^ 5 + 14 * X ^ 6 + 2 * X ^ 7 + 14 * X ^ 8 - 10 * X ^ 9 + 25 * X ^ 10 + 11 * X ^ 11 - 6 * X ^ 12) : PowerSeries ℤ) = C 3 * X ^ 1 + C 9 * X ^ 2 + C 24 * X ^ 3 + C 6 * X ^ 4 + C 42 * X ^ 5 + C 6 * X ^ 6 + C 42 * X ^ 7 + C 6 * X ^ 8 + C 42 * X ^ 9 - C 30 * X ^ 10 + C 75 * X ^ 11 + C 33 * X ^ 12 - C 18 * X ^ 13 := by
    simp only [map_ofNat]; ring
  rw [hQ, hP]
  ext m
  simp only [map_sub, map_add, coeff_C_mul_X_pow]
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, coeff_mul_X_pow', coeff_mk, coeff_one]
  rcases lt_or_ge m 14 with hm | hm
  · interval_cases m <;> decide
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 14 := ⟨m - 14, by omega⟩
    simp only [show n + 14 - 1 = n + 13 by omega, show 1 ≤ n + 14 by omega, show n + 14 - 2 = n + 12 by omega, show 2 ≤ n + 14 by omega, show n + 14 - 3 = n + 11 by omega, show 3 ≤ n + 14 by omega, show n + 14 - 10 = n + 4 by omega, show 10 ≤ n + 14 by omega, show n + 14 - 11 = n + 3 by omega, show 11 ≤ n + 14 by omega, show n + 14 - 12 = n + 2 by omega, show 12 ≤ n + 14 by omega, show n + 14 - 13 = n + 1 by omega, show 13 ≤ n + 14 by omega, show n + 14 ≠ 1 by omega, show n + 14 ≠ 2 by omega, show n + 14 ≠ 3 by omega, show n + 14 ≠ 4 by omega, show n + 14 ≠ 5 by omega, show n + 14 ≠ 6 by omega, show n + 14 ≠ 7 by omega, show n + 14 ≠ 8 by omega, show n + 14 ≠ 9 by omega, show n + 14 ≠ 10 by omega, show n + 14 ≠ 11 by omega, show n + 14 ≠ 12 by omega, show n + 14 ≠ 13 by omega, if_true, if_false]
    rw [a]
    try simp only [add_zero]
    ring
