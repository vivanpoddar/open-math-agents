import OMAStatements.S_oeis_a121177
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a121177.main := by
  intro n hn
  simp only [OMA.S_oeis_a121177.a, OMA.S_oeis_a121177.m]
  have h2 : (2 * n) / 2 = n := by omega
  rw [h2, pow_mul]
  norm_num
  rw [zpow_sub₀ (by norm_num : (5 : ℚ) ≠ 0), zpow_one, zpow_natCast]
  field_simp
  ring
