import OMAStatements.S_oeis_a163250
import Mathlib

/-!
Proof of the recurrence a(n) = (n-1)^2 + a(n-1) + a(n-2) for A163250,
a(n) = Fibonacci(n+6) - (n^2 + 4*n + 8), stated over the natural numbers.

First n^2 + 4n + 8 <= Fibonacci(n+6) for all n (induction), so the truncated subtractions are true
subtractions. Then the Fibonacci parts cancel by F(n+6) = F(n+5) + F(n+4) and the polynomial parts
cancel identically.
-/

namespace OMA.P250

lemma L : ∀ n : ℕ, n ^ 2 + 4 * n + 8 ≤ Nat.fib (n + 6)
    ∧ (n + 1) ^ 2 + 4 * (n + 1) + 8 ≤ Nat.fib (n + 7) := by
  intro n
  induction n with
  | zero => constructor <;> decide
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have h := Nat.fib_add_two (n := n + 6)
    rw [show n + 1 + 7 = n + 6 + 2 from rfl, h]
    nlinarith [ih.1, ih.2]

end OMA.P250

theorem OMA.solution : type_of% @OMA.S_oeis_a163250.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have e1 : m + 3 - 1 = m + 2 := by omega
  have e2 : m + 3 - 2 = m + 1 := by omega
  simp only [OMA.S_oeis_a163250.a, e1, e2]
  have l3 := (OMA.P250.L (m + 3)).1
  have l2 := (OMA.P250.L (m + 2)).1
  have l1 := (OMA.P250.L (m + 1)).1
  have hf : Nat.fib (m + 3 + 6) = Nat.fib (m + 1 + 6) + Nat.fib (m + 2 + 6) := by
    rw [show m + 3 + 6 = m + 7 + 2 by omega, show m + 1 + 6 = m + 7 by omega,
      show m + 2 + 6 = m + 7 + 1 by omega, Nat.fib_add_two]
  zify [l1, l2, l3]
  rw [hf]
  push_cast
  ring

