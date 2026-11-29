import OMAStatements.S_oeis_a217471
import Mathlib

open OMA.S_oeis_a217471

namespace OMA.P

lemma cas : ∀ m : ℕ, ((Nat.fib (m + 1) : ℤ)) ^ 2 - (Nat.fib (m + 1) : ℤ) * Nat.fib m
    - (Nat.fib m : ℤ) ^ 2 = (-1) ^ m := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.fib_add_two, pow_succ]
    push_cast
    linear_combination -ih

lemma casq (n : ℕ) : ((Nat.fib (2 * n + 2) : ℚ)) ^ 2 - (Nat.fib (2 * n + 2) : ℚ) * Nat.fib (2 * n + 1)
    - (Nat.fib (2 * n + 1) : ℚ) ^ 2 = -1 := by
  have h := cas (2 * n + 1)
  rw [show (-1 : ℤ) ^ (2 * n + 1) = -1 from by rw [pow_succ, pow_mul]; norm_num] at h
  exact_mod_cast h

end OMA.P

theorem OMA.solution : type_of% @OMA.S_oeis_a217471.main := by
  intro n
  induction n with
  | zero => simp [a]
  | succ n ih =>
    have hs : a (n + 1) = a n + Nat.fib (2 * n + 2) ^ 5 := by
      unfold a
      rw [Finset.sum_range_succ, show 2 * (n + 1) = 2 * n + 2 from by ring]
    have hf : Nat.fib (2 * (n + 1) + 1) = Nat.fib (2 * n + 1) + Nat.fib (2 * n + 2) := by
      rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 from by ring, Nat.fib_add_two]
    have hrel := OMA.P.casq n
    rw [hs, hf]
    push_cast
    rw [ih]
    linear_combination (5 * (Nat.fib (2 * n + 2) : ℚ) * (8 * (Nat.fib (2 * n + 2) : ℚ) ^ 2
      + 4 * (Nat.fib (2 * n + 2) : ℚ) * (Nat.fib (2 * n + 1) : ℚ)
      + 4 * (Nat.fib (2 * n + 1) : ℚ) ^ 2 - 5) / 44) * hrel
