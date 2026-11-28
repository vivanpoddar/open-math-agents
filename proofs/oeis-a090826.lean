import OMAStatements.S_oeis_a090826
import Mathlib

/-!
Proof of Mathar's recurrence for A090826 (convolution of Catalan and Fibonacci numbers).

The Fibonacci recurrence gives a(n + 2) = a(n + 1) + a(n) + Catalan(n + 1), and the Catalan
recurrence (n + 2) Catalan(n + 1) = (4 n + 2) Catalan(n) then gives the stated recurrence.
-/

namespace OMA.P090826

open Finset

lemma cat_rec (N : ℕ) :
    ((N : ℤ) + 2) * catalan (N + 1) = (4 * (N : ℤ) + 2) * catalan N := by
  have h1 := succ_mul_catalan_eq_centralBinom (N + 1)
  have h2 := succ_mul_catalan_eq_centralBinom N
  have h3 := Nat.succ_mul_centralBinom_succ N
  have hne : (N : ℤ) + 1 ≠ 0 := by positivity
  have h1' : ((N : ℤ) + 2) * catalan (N + 1) = (N + 1).centralBinom := by
    have : ((N + 1 + 1 : ℕ) : ℤ) * catalan (N + 1) = (N + 1).centralBinom := by
      exact_mod_cast h1
    push_cast at this
    linear_combination this
  have h2' : ((N : ℤ) + 1) * catalan N = N.centralBinom := by exact_mod_cast h2
  have h3' : ((N : ℤ) + 1) * (N + 1).centralBinom = 2 * (2 * N + 1) * N.centralBinom := by
    exact_mod_cast h3
  apply mul_left_cancel₀ hne
  linear_combination ((N : ℤ) + 1) * h1' + h3' - 2 * (2 * (N : ℤ) + 1) * h2'

lemma step (n : ℕ) : OMA.S_oeis_a090826.a (n + 2)
    = OMA.S_oeis_a090826.a (n + 1) + OMA.S_oeis_a090826.a n + catalan (n + 1) := by
  have h2 : OMA.S_oeis_a090826.a (n + 2)
      = ∑ k ∈ range (n + 1), (Nat.fib (k + 2) : ℤ) * (catalan (n - k) : ℤ) + catalan (n + 1) := by
    unfold OMA.S_oeis_a090826.a
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp
  have h1 : OMA.S_oeis_a090826.a (n + 1)
      = ∑ k ∈ range (n + 1), (Nat.fib (k + 1) : ℤ) * (catalan (n - k) : ℤ) := by
    unfold OMA.S_oeis_a090826.a
    rw [Finset.sum_range_succ']
    simp
  have h0 : OMA.S_oeis_a090826.a n
      = ∑ k ∈ range (n + 1), (Nat.fib k : ℤ) * (catalan (n - k) : ℤ) := rfl
  rw [h2, h1, h0, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.fib_add_two]
  push_cast
  ring

end OMA.P090826

theorem OMA.solution : type_of% @OMA.S_oeis_a090826.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 3 := ⟨n - 3, by omega⟩
  have s1 := OMA.P090826.step (N + 1)
  have s0 := OMA.P090826.step N
  have c := OMA.P090826.cat_rec (N + 1)
  have e1 : N + 3 - 1 = N + 2 := by omega
  have e2 : N + 3 - 2 = N + 1 := by omega
  have e3 : N + 3 - 3 = N := by omega
  rw [e1, e2, e3]
  have e4 : N + 1 + 2 = N + 3 := by omega
  have e5 : N + 1 + 1 = N + 2 := by omega
  rw [e4, e5] at s1
  rw [e5] at c
  push_cast at c ⊢
  linear_combination ((N : ℤ) + 3) * s1 - (4 * (N : ℤ) + 6) * s0 + c
