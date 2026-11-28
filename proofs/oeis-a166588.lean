import OMAStatements.S_oeis_a166588
import Mathlib

/-!
Proof of Mathar's recurrence for A166588 (partial sums of A097331).

The terms b = A097331 satisfy (n + 3) b(n + 2) = 4 n b(n), by the Catalan recurrence
(n + 2) Catalan(n + 1) = (4 n + 2) Catalan(n) at odd n and trivially at even n. The stated
recurrence is this identity written with b(n) = a(n) - a(n - 1).
-/

namespace OMA.P166588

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

lemma b_even (j : ℕ) : OMA.S_oeis_a166588.b (2 * j + 2) = 0 := by
  unfold OMA.S_oeis_a166588.b
  rw [if_neg (by omega), if_neg (by omega)]

lemma b_odd (j : ℕ) : OMA.S_oeis_a166588.b (2 * j + 1) = catalan j := by
  unfold OMA.S_oeis_a166588.b
  rw [if_neg (by omega), if_pos (by omega)]
  have e : (2 * j + 1 - 1) / 2 = j := by omega
  rw [e]

lemma b_rec (n : ℕ) : ((n : ℤ) + 3) * OMA.S_oeis_a166588.b (n + 2)
    = 4 * (n : ℤ) * OMA.S_oeis_a166588.b n := by
  rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
  · rw [b_even]
    cases j with
    | zero => simp
    | succ i =>
      have e : 2 * (i + 1) = 2 * i + 2 := by ring
      rw [e, b_even]
      simp
  · have e : 2 * j + 1 + 2 = 2 * (j + 1) + 1 := by ring
    rw [e, b_odd, b_odd]
    have c := cat_rec j
    push_cast
    linear_combination 2 * c

lemma a_succ (n : ℕ) : OMA.S_oeis_a166588.a (n + 1)
    = OMA.S_oeis_a166588.a n + OMA.S_oeis_a166588.b (n + 1) := by
  unfold OMA.S_oeis_a166588.a
  rw [Finset.sum_range_succ]

end OMA.P166588

theorem OMA.solution : type_of% @OMA.S_oeis_a166588.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 3 := ⟨n - 3, by omega⟩
  have s3 := OMA.P166588.a_succ (N + 2)
  have s1 := OMA.P166588.a_succ N
  have br := OMA.P166588.b_rec (N + 1)
  have e1 : N + 3 - 1 = N + 2 := by omega
  have e2 : N + 3 - 2 = N + 1 := by omega
  have e3 : N + 3 - 3 = N := by omega
  rw [e1, e2, e3]
  have e4 : N + 2 + 1 = N + 3 := by omega
  have e5 : N + 1 + 2 = N + 3 := by omega
  rw [e4] at s3
  rw [e5] at br
  push_cast at br ⊢
  linear_combination (-((N : ℤ) + 4)) * s3 + 4 * ((N : ℤ) + 1) * s1 - br
