import OMAStatements.S_oeis_a401236
import Mathlib

namespace OMA401236Aux

open OMA.S_oeis_a401236

theorem primeAt_prime (i : ℕ) : (primeAt i).Prime := Nat.prime_nth_prime i

theorem weight_succ (i : ℕ) : primeWeight (i + 1) = primeWeight i * primeAt i := by
  unfold primeWeight; rw [Finset.prod_range_succ]

theorem weight_pos (i : ℕ) : 0 < primeWeight i := by
  unfold primeWeight
  exact Finset.prod_pos (fun j _ => (primeAt_prime j).pos)

theorem weight_ge (i : ℕ) : 2 ^ i ≤ primeWeight i := by
  induction i with
  | zero => simp [primeWeight]
  | succ i ih =>
    rw [weight_succ, pow_succ]
    exact Nat.mul_le_mul ih (primeAt_prime i).two_le

theorem radix (m : ℕ) : ∀ K, m = (∑ i ∈ Finset.range K, primeDigit m i * primeWeight i) +
    m / primeWeight K * primeWeight K := by
  intro K
  induction K with
  | zero => simp [primeWeight]
  | succ K ih =>
    rw [Finset.sum_range_succ, weight_succ, ← Nat.div_div_eq_div_mul]
    have h := Nat.mod_add_div (m / primeWeight K) (primeAt K)
    simp only [primeDigit] at ih ⊢
    nth_rewrite 1 [ih]
    nth_rewrite 1 [← h]
    ring

noncomputable def L (n : ℕ) : ℕ :=
  (n.primeFactorsList.map (fun p => primeWeight (Nat.count Nat.Prime p))).sum

theorem L_mul (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) : L (a * b) = L a + L b := by
  unfold L
  rw [((Nat.perm_primeFactorsList_mul ha hb).map _).sum_eq, List.map_append, List.sum_append]

theorem L_pow (i e : ℕ) : L (primeAt i ^ e) = e * primeWeight i := by
  unfold L
  rw [(primeAt_prime i).primeFactorsList_pow, List.map_replicate, List.sum_replicate, smul_eq_mul]
  unfold primeAt
  rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]

theorem L_prod (e : ℕ → ℕ) (K : ℕ) :
    L (∏ i ∈ Finset.range K, primeAt i ^ e i) = ∑ i ∈ Finset.range K, e i * primeWeight i := by
  induction K with
  | zero => simp [L]
  | succ K ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, L_mul, ih, L_pow]
    · exact Finset.prod_ne_zero_iff.2 (fun j _ => pow_ne_zero _ (primeAt_prime j).ne_zero)
    · exact pow_ne_zero _ (primeAt_prime K).ne_zero

theorem log_exp (m : ℕ) : primorialLog (primorialExp m) = m := by
  have h1 : primorialLog (primorialExp m) =
      ∑ i ∈ Finset.range m, primeDigit m i * primeWeight i := L_prod (primeDigit m) m
  have hW : m < primeWeight m := lt_of_lt_of_le (Nat.lt_two_pow_self) (weight_ge m)
  have h0 : m / primeWeight m = 0 := Nat.div_eq_of_lt hW
  have := radix m m
  rw [h0, zero_mul, add_zero] at this
  rw [h1, ← this]

end OMA401236Aux

open OMA.S_oeis_a401236 in
theorem OMA.solution : type_of% @OMA.S_oeis_a401236.main := by
  intro n
  unfold a
  rw [OMA401236Aux.log_exp]
  exact (Nat.find_spec (Nat.exists_infinite_primes (primeWeight n + 2))).2
