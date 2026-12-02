import OMAStatements.S_oeis_a101348
import Mathlib

open PowerSeries OMA.S_oeis_a101348 in
theorem OMA.solution : type_of% @OMA.S_oeis_a101348.main := by
  have hQ : ((1 - X) ^ 2 * (1 + X ^ 2) ^ 2 * (1 + X + X ^ 2) * (1 - X ^ 2 + X ^ 4) ^ 2 : PowerSeries ℤ) = 1 - X ^ 1 - X ^ 3 + X ^ 4 + X ^ 6 + X ^ 6 - X ^ 7 - X ^ 7 - X ^ 9 - X ^ 9 + X ^ 10 + X ^ 10 + X ^ 12 - X ^ 13 - X ^ 15 + X ^ 16 := by ring
  have hP : (X * (1 + X ^ 2 - X ^ 3 - 2 * X ^ 4 + 2 * X ^ 5 - X ^ 6 + 2 * X ^ 7 - X ^ 8 + X ^ 9) : PowerSeries ℤ) = C 1 * X ^ 1 + C 1 * X ^ 3 - C 1 * X ^ 4 - C 2 * X ^ 5 + C 2 * X ^ 6 - C 1 * X ^ 7 + C 2 * X ^ 8 - C 1 * X ^ 9 + C 1 * X ^ 10 := by
    simp only [map_ofNat, map_one]; ring
  rw [hQ, hP]
  ext m
  simp only [map_sub, map_add, coeff_C_mul_X_pow]
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, coeff_mul_X_pow', coeff_mk, coeff_one]
  rcases lt_or_ge m 16 with hm | hm
  · interval_cases m <;> decide
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 16 := ⟨m - 16, by omega⟩
    simp only [show n + 16 - 1 = n + 15 by omega, show 1 ≤ n + 16 by omega, show n + 16 - 3 = n + 13 by omega, show 3 ≤ n + 16 by omega, show n + 16 - 4 = n + 12 by omega, show 4 ≤ n + 16 by omega, show n + 16 - 6 = n + 10 by omega, show 6 ≤ n + 16 by omega, show n + 16 - 7 = n + 9 by omega, show 7 ≤ n + 16 by omega, show n + 16 - 9 = n + 7 by omega, show 9 ≤ n + 16 by omega, show n + 16 - 10 = n + 6 by omega, show 10 ≤ n + 16 by omega, show n + 16 - 12 = n + 4 by omega, show 12 ≤ n + 16 by omega, show n + 16 - 13 = n + 3 by omega, show 13 ≤ n + 16 by omega, show n + 16 - 15 = n + 1 by omega, show 15 ≤ n + 16 by omega, show n + 16 - 16 = n by omega, show 16 ≤ n + 16 by omega, show n + 16 ≠ 1 by omega, show n + 16 ≠ 3 by omega, show n + 16 ≠ 4 by omega, show n + 16 ≠ 5 by omega, show n + 16 ≠ 6 by omega, show n + 16 ≠ 7 by omega, show n + 16 ≠ 8 by omega, show n + 16 ≠ 9 by omega, show n + 16 ≠ 10 by omega, if_true, if_false]
    rw [a]
    try simp only [add_zero]
    ring
