import OMAStatements.S_mse_2084716
import Mathlib

open OMA.S_mse_2084716 in
theorem OMA.solution : type_of% @OMA.S_mse_2084716.main := by
  intro n
  constructor
  · induction n with
    | zero => simp [aTerm, Nat.factorial]
    | succ n ih =>
      rw [aTerm, ih]
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, show 3 * (n + 1) + 2 = 3 * n + 2 + 1 + 1 + 1 by ring]
      simp only [Nat.factorial_succ]
      push_cast
      field_simp
      ring
  · induction n with
    | zero => simp [bTerm]; try norm_num [Nat.choose]
    | succ n ih =>
      rw [bTerm, ih]
      have h1 : n + 1 ≤ 3 * (n + 1) := by omega
      have h2 : n + 1 + 1 ≤ 3 * (n + 1 + 1) := by omega
      rw [Nat.cast_choose ℚ h1, Nat.cast_choose ℚ h2,
        show 3 * (n + 1) - (n + 1) = 2 * n + 1 + 1 by omega,
        show 3 * (n + 1 + 1) - (n + 1 + 1) = 2 * n + 1 + 1 + 1 + 1 by omega,
        show 3 * (n + 1 + 1) = 3 * n + 2 + 1 + 1 + 1 + 1 by ring,
        show 3 * (n + 1) = 3 * n + 2 + 1 by ring]
      simp only [Nat.factorial_succ]
      push_cast
      field_simp
      ring
