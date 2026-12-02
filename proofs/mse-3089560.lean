import OMAStatements.S_mse_3089560
import Mathlib

open OMA.S_mse_3089560 in
theorem OMA.solution : type_of% @OMA.S_mse_3089560.main := by
  intro n
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    unfold label; split_ifs <;> omega
  · intro i j hi hj h
    unfold label at h; split_ifs at h <;> omega
  · intro v hv
    by_cases h2 : 2 * v ≤ n
    · refine ⟨2 * v, h2, ?_⟩
      unfold label; rw [if_pos (by omega)]; omega
    · refine ⟨2 * (n - v) + 1, by omega, ?_⟩
      unfold label; rw [if_neg (by omega)]; omega
  · intro i hi
    unfold label
    rcases Nat.even_or_odd' i with ⟨a, rfl | rfl⟩
    · rw [if_neg (by omega), if_pos (by omega)]
      rw [show 2 * a / 2 = a by omega, show (2 * a + 1) / 2 = a by omega]
      have : ((n - a : ℕ) : ℤ) - (a : ℤ) = ((n - 2 * a : ℕ) : ℤ) := by omega
      rw [this, Int.natAbs_natCast]
    · rw [if_pos (by omega), if_neg (by omega)]
      rw [show (2 * a + 1 + 1) / 2 = a + 1 by omega, show (2 * a + 1) / 2 = a by omega]
      have : ((a + 1 : ℕ) : ℤ) - ((n - a : ℕ) : ℤ) = -((n - (2 * a + 1) : ℕ) : ℤ) := by omega
      rw [this, Int.natAbs_neg, Int.natAbs_natCast]
