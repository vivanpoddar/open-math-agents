import OMAStatements.S_oeis_a163250
import Mathlib

/-!
Proof of the recurrence a(n) = (n-1)^2 + a(n-1) + a(n-2) for A163250,
a(n) = Fibonacci(n+6) - (n^2 + 4*n + 8): the Fibonacci parts cancel by
F(n+6) = F(n+5) + F(n+4), and the polynomial parts cancel identically.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a163250.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have e1 : m + 3 - 1 = m + 2 := by omega
  have e2 : m + 3 - 2 = m + 1 := by omega
  simp only [OMA.S_oeis_a163250.a, e1, e2]
  have h : (Nat.fib (m + 3 + 6) : ℤ) = Nat.fib (m + 1 + 6) + Nat.fib (m + 2 + 6) := by
    rw [show m + 3 + 6 = m + 7 + 2 by omega, show m + 1 + 6 = m + 7 by omega,
      show m + 2 + 6 = m + 7 + 1 by omega, Nat.fib_add_two]
    push_cast
    ring
  rw [h]
  push_cast
  ring
