import OMAStatements.S_oeis_a305314
import Mathlib

namespace OMA.H305314

lemma fib_rec (k : ℕ) : (Nat.fib (k + 4) : ℤ) = 3 * Nat.fib (k + 2) - Nat.fib k := by
  have h1 := Nat.fib_add_two (n := k)
  have h2 := Nat.fib_add_two (n := k + 1)
  have h3 := Nat.fib_add_two (n := k + 2)
  push_cast [h1, h2, h3] at *
  ring

lemma markov (n : ℕ) :
    (1 : ℤ) + (Nat.fib (2 * n + 1) : ℤ) ^ 2 + (Nat.fib (2 * n + 3) : ℤ) ^ 2 =
      3 * (Nat.fib (2 * n + 1) : ℤ) * (Nat.fib (2 * n + 3) : ℤ) := by
  induction n with
  | zero => norm_num [Nat.fib_add_two]
  | succ n ih =>
    have e1 : 2 * (n + 1) + 1 = 2 * n + 3 := by ring
    have e2 : 2 * (n + 1) + 3 = (2 * n + 1) + 4 := by ring
    rw [e1, e2, fib_rec]
    rw [show 2 * n + 1 + 2 = 2 * n + 3 by ring]
    linear_combination ih

end OMA.H305314

theorem OMA.solution : type_of% @OMA.S_oeis_a305314.main := by
  intro n
  refine ⟨Nat.fib_pos.mpr (by omega), Nat.fib_mono (by omega), ?_⟩
  have := OMA.H305314.markov n
  exact_mod_cast this
