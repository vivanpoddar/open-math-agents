import OMAStatements.S_oeis_a098519
import Mathlib

open OMA.S_oeis_a098519 Finset

namespace OMA.P

/-- the summand of a(n)/n! -/
def u (n k : ℕ) : ℚ :=
  if 2 * k + 1 ≤ n then
    (3 : ℚ) ^ k / ((k.factorial : ℚ) * ((k + 1).factorial : ℚ) * ((n - 2 * k - 1).factorial : ℚ))
  else 0

/-- the telescoping certificate -4 k (k+1) u(n,k) -/
def g (n k : ℕ) : ℚ :=
  if 2 * k + 1 ≤ n then
    -4 * (k : ℚ) * ((k : ℚ) + 1) * (3 : ℚ) ^ k
      / ((k.factorial : ℚ) * ((k + 1).factorial : ℚ) * ((n - 2 * k - 1).factorial : ℚ))
  else 0

lemma a_eq (n K : ℕ) (h : n / 2 + 1 ≤ K) :
    a n = (n.factorial : ℚ) * ∑ k ∈ range K, u n k := by
  unfold a
  congr 1
  show ∑ k ∈ range (n / 2 + 1), u n k = ∑ k ∈ range K, u n k
  apply sum_subset (range_subset_range.2 h)
  intro k hk hk'
  simp only [mem_range, not_lt] at hk hk'
  unfold u
  exact if_neg (by omega)

lemma key (m k : ℕ) :
    (((m : ℚ) + 2) ^ 2 - 1) * u (m + 2) k - (2 * ((m : ℚ) + 2) - 1) * u (m + 1) k - 11 * u m k
      = g (m + 2) (k + 1) - g (m + 2) k := by
  have hk : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have hk2 : ((k : ℚ) + 2) ≠ 0 := by positivity
  unfold u g
  rcases lt_trichotomy (2 * k + 1) (m + 1) with h | h | h
  · obtain ⟨j, rfl⟩ : ∃ j, m = 2 * k + 1 + j := ⟨m - (2 * k + 1), by omega⟩
    have hj : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    have hj1 : ((j : ℚ) + 1) ≠ 0 := by positivity
    have hj2 : ((j : ℚ) + 2) ≠ 0 := by positivity
    have c1 : 2 * k + 1 ≤ 2 * k + 1 + j + 2 := by omega
    have c2 : 2 * k + 1 ≤ 2 * k + 1 + j + 1 := by omega
    have c3 : 2 * k + 1 ≤ 2 * k + 1 + j := by omega
    have c4 : 2 * (k + 1) + 1 ≤ 2 * k + 1 + j + 2 := by omega
    simp only [if_pos c1, if_pos c2, if_pos c3, if_pos c4]
    rw [show 2 * k + 1 + j + 2 - 2 * k - 1 = j + 2 by omega,
      show 2 * k + 1 + j + 1 - 2 * k - 1 = j + 1 by omega,
      show 2 * k + 1 + j - 2 * k - 1 = j by omega,
      show 2 * k + 1 + j + 2 - 2 * (k + 1) - 1 = j by omega]
    simp only [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · obtain rfl : m = 2 * k := by omega
    have c1 : 2 * k + 1 ≤ 2 * k + 2 := by omega
    have c2 : 2 * k + 1 ≤ 2 * k + 1 := le_rfl
    have c3 : ¬ (2 * k + 1 ≤ 2 * k) := by omega
    have c4 : ¬ (2 * (k + 1) + 1 ≤ 2 * k + 2) := by omega
    simp only [if_pos c1, if_pos c2, if_neg c3, if_neg c4]
    rw [show 2 * k + 2 - 2 * k - 1 = 1 by omega, show 2 * k + 1 - 2 * k - 1 = 0 by omega]
    simp only [Nat.factorial_succ, Nat.factorial_zero]
    push_cast
    field_simp
    ring
  · rcases Nat.lt_or_ge (m + 2) (2 * k + 1) with h2 | h2
    · have c1 : ¬ (2 * k + 1 ≤ m + 2) := by omega
      have c2 : ¬ (2 * k + 1 ≤ m + 1) := by omega
      have c3 : ¬ (2 * k + 1 ≤ m) := by omega
      have c4 : ¬ (2 * (k + 1) + 1 ≤ m + 2) := by omega
      simp only [if_neg c1, if_neg c2, if_neg c3, if_neg c4]
      ring
    · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
      obtain rfl : m = 2 * i + 1 := by omega
      have c1 : 2 * (i + 1) + 1 ≤ 2 * i + 1 + 2 := by omega
      have c2 : ¬ (2 * (i + 1) + 1 ≤ 2 * i + 1 + 1) := by omega
      have c3 : ¬ (2 * (i + 1) + 1 ≤ 2 * i + 1) := by omega
      have c4 : ¬ (2 * (i + 1 + 1) + 1 ≤ 2 * i + 1 + 2) := by omega
      simp only [if_pos c1, if_neg c2, if_neg c3, if_neg c4]
      rw [show 2 * i + 1 + 2 - 2 * (i + 1) - 1 = 0 by omega]
      simp only [Nat.factorial_succ, Nat.factorial_zero]
      push_cast
      field_simp
      ring

end OMA.P

open OMA.P in
theorem OMA.solution : type_of% @OMA.S_oeis_a098519.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have e1 : m + 2 - 1 = m + 1 := by omega
  have e2 : m + 2 - 2 = m := by omega
  rw [e1, e2, a_eq (m + 2) ((m + 2) / 2 + 1) le_rfl, a_eq (m + 1) ((m + 2) / 2 + 1) (by omega),
    a_eq m ((m + 2) / 2 + 1) (by omega)]
  have hsum : ∑ k ∈ range ((m + 2) / 2 + 1),
      ((((m : ℚ) + 2) ^ 2 - 1) * u (m + 2) k - (2 * ((m : ℚ) + 2) - 1) * u (m + 1) k - 11 * u m k)
        = 0 := by
    rw [sum_congr rfl (fun k _ => key m k), sum_range_sub (fun k => g (m + 2) k)]
    have g0 : g (m + 2) 0 = 0 := by
      unfold g
      simp
    have gK : g (m + 2) ((m + 2) / 2 + 1) = 0 := by
      unfold g
      exact if_neg (by omega)
    rw [g0, gK, sub_zero]
  simp only [sum_sub_distrib, ← mul_sum] at hsum
  rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]
  push_cast
  linear_combination (((m : ℚ) + 2) * ((m : ℚ) + 1) * (m.factorial : ℚ)) * hsum
