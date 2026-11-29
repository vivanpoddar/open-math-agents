import OMAStatements.S_oeis_a341920
import Mathlib

open OMA.S_oeis_a341920

theorem OMA.solution : type_of% @OMA.S_oeis_a341920.main := by
  intro n hn
  have h1 : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have h53 : (5 * (n : ℚ) - 3) ≠ 0 := by linarith
  have f3 : ((3 * n + 3).factorial : ℚ) =
      (3 * (n : ℚ) + 3) * (3 * n + 2) * (3 * n + 1) * ((3 * n).factorial : ℚ) := by
    rw [show 3 * n + 3 = (3 * n + 2) + 1 from rfl, Nat.factorial_succ,
      show 3 * n + 2 = (3 * n + 1) + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have f1 : ((n + 1).factorial : ℚ) = ((n : ℚ) + 1) * (n.factorial : ℚ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have f2 : ((2 * n + 2).factorial : ℚ) =
      (2 * (n : ℚ) + 2) * (2 * n + 1) * ((2 * n).factorial : ℚ) := by
    rw [show 2 * n + 2 = (2 * n + 1) + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have c0 : (Nat.choose (3 * n) n : ℚ) =
      ((3 * n).factorial : ℚ) / ((n.factorial : ℚ) * ((2 * n).factorial : ℚ)) := by
    rw [Nat.cast_choose ℚ (by omega : n ≤ 3 * n), show 3 * n - n = 2 * n from by omega]
  have c1 : (Nat.choose (3 * (n + 1)) (n + 1) : ℚ) =
      ((3 * n + 3).factorial : ℚ) / (((n + 1).factorial : ℚ) * ((2 * n + 2).factorial : ℚ)) := by
    rw [Nat.cast_choose ℚ (by omega : n + 1 ≤ 3 * (n + 1)),
      show 3 * (n + 1) - (n + 1) = 2 * n + 2 from by omega, show 3 * (n + 1) = 3 * n + 3 from by ring]
  have p1 : (n.factorial : ℚ) ≠ 0 := by positivity
  have p2 : ((2 * n).factorial : ℚ) ≠ 0 := by positivity
  have p3 : ((3 * n).factorial : ℚ) ≠ 0 := by positivity
  unfold a
  rw [c0, c1, f3, f1, f2]
  push_cast
  field_simp
  ring
