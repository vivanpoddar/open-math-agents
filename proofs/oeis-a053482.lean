import OMAStatements.S_oeis_a053482
import Mathlib

namespace OMA.P053482

open OMA.S_oeis_a053482

/-- T x n = Sum_k C(n,k) k! x^k. -/
def T (x : ℤ) (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * (k.factorial : ℤ) * x ^ k

lemma T_succ (x : ℤ) (n : ℕ) : T x (n + 1) = 1 + ((n : ℤ) + 1) * x * T x n := by
  unfold T
  rw [Finset.sum_range_succ', Finset.mul_sum]
  have h : ∀ k ∈ Finset.range (n + 1),
      ((n + 1).choose (k + 1) : ℤ) * ((k + 1).factorial : ℤ) * x ^ (k + 1)
        = ((n : ℤ) + 1) * x * ((n.choose k : ℤ) * (k.factorial : ℤ) * x ^ k) := by
    intro k _
    have h1 : ((n : ℤ) + 1) * (n.choose k : ℤ) = ((n + 1).choose (k + 1) : ℤ) * ((k : ℤ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n k
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    linear_combination (-(k.factorial : ℤ) * x ^ k * x) * h1
  rw [Finset.sum_congr rfl h]
  simp
  ring

lemma a_eq (n : ℕ) : a n = 2 * T 2 n - T 1 n := by
  unfold a T
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [pow_succ, one_pow]
  ring

end OMA.P053482

theorem OMA.solution : type_of% @OMA.S_oeis_a053482.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have e1 : m + 3 - 1 = m + 2 := by omega
  have e2 : m + 3 - 2 = m + 1 := by omega
  have e3 : m + 3 - 3 = m := by omega
  rw [e1, e2, e3, OMA.P053482.a_eq, OMA.P053482.a_eq, OMA.P053482.a_eq, OMA.P053482.a_eq]
  have u3 : OMA.P053482.T 2 (m + 3) = 1 + (((m + 2 : ℕ) : ℤ) + 1) * 2 * OMA.P053482.T 2 (m + 2) :=
    OMA.P053482.T_succ 2 (m + 2)
  have u2 : OMA.P053482.T 2 (m + 2) = 1 + (((m + 1 : ℕ) : ℤ) + 1) * 2 * OMA.P053482.T 2 (m + 1) :=
    OMA.P053482.T_succ 2 (m + 1)
  have u1 : OMA.P053482.T 2 (m + 1) = 1 + ((m : ℤ) + 1) * 2 * OMA.P053482.T 2 m :=
    OMA.P053482.T_succ 2 m
  have v3 : OMA.P053482.T 1 (m + 3) = 1 + (((m + 2 : ℕ) : ℤ) + 1) * 1 * OMA.P053482.T 1 (m + 2) :=
    OMA.P053482.T_succ 1 (m + 2)
  have v2 : OMA.P053482.T 1 (m + 2) = 1 + (((m + 1 : ℕ) : ℤ) + 1) * 1 * OMA.P053482.T 1 (m + 1) :=
    OMA.P053482.T_succ 1 (m + 1)
  have v1 : OMA.P053482.T 1 (m + 1) = 1 + ((m : ℤ) + 1) * 1 * OMA.P053482.T 1 m :=
    OMA.P053482.T_succ 1 m
  rw [u3, u2, u1, v3, v2, v1]
  push_cast
  ring
