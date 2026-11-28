import OMAStatements.S_oeis_a163198
import Mathlib

open OMA.S_oeis_a163198

namespace OMA.P

lemma f1 (m : ℕ) : Nat.fib (2 * (m + 1) + 1) = Nat.fib (2 * m + 1) + Nat.fib (2 * m + 2) := by
  rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, Nat.fib_add_two]

lemma f2 (m : ℕ) : Nat.fib (2 * (m + 1) + 2) = Nat.fib (2 * m + 2) + Nat.fib (2 * (m + 1) + 1) := by
  rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 2 by ring, Nat.fib_add_two,
    show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by ring]

/-- F(2m+1)^2 + F(2m+1) F(2m+2) - F(2m+2)^2 = 1 -/
lemma cas (m : ℕ) : ((Nat.fib (2 * m + 1) : ℚ)) ^ 2
    + (Nat.fib (2 * m + 1) : ℚ) * (Nat.fib (2 * m + 2) : ℚ) - (Nat.fib (2 * m + 2) : ℚ) ^ 2 = 1 := by
  induction m with
  | zero => norm_num [Nat.fib_add_two]
  | succ m ih =>
    rw [f2, f1]
    push_cast
    linear_combination ih

end OMA.P

open OMA.P in
theorem OMA.solution : type_of% @OMA.S_oeis_a163198.main := by
  intro n
  induction n with
  | zero => simp [a]
  | succ n ih =>
    have hs : a (n + 1) = a n + Nat.fib (2 * (n + 1)) ^ 3 := by
      unfold a
      rw [Finset.sum_Icc_succ_top (by omega)]
    rw [hs]
    push_cast
    rw [ih, f1 n, show 2 * (n + 1) = 2 * n + 2 by ring]
    push_cast
    linear_combination (-(3 * (Nat.fib (2 * n + 2) : ℚ) / 4)) * cas n
