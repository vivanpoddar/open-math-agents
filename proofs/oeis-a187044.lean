import OMAStatements.S_oeis_a187044
import Mathlib

open OMA.S_oeis_a187044 Finset

namespace OMA.P187044

lemma T_gt : ∀ (n k : ℕ), n < k → T n k = 0
  | 0, k, h => by
    rw [T, if_neg (by omega)]
  | 1, k, h => by
    rw [T, if_neg (by omega)]
  | n + 2, k, h => by
    rw [T, if_neg (by omega), if_pos h]

lemma T_diag (n : ℕ) : T (n + 2) (n + 2) = 1 := by
  rw [T, if_pos rfl]

lemma T_rec (n k : ℕ) (h : k < n + 2) : T (n + 2) k = T (n + 1) k + ((n : ℤ) + 1) * T n k := by
  rw [T, if_neg (by omega), if_neg (by omega)]

/-- a(n+2) = a(n+1) + (n+1)*a(n) + 1 -/
lemma key (n : ℕ) : a (n + 2) = a (n + 1) + ((n : ℤ) + 1) * a n + 1 := by
  unfold a
  rw [sum_range_succ, T_diag]
  have h1 : ∑ k ∈ range (n + 2), T (n + 2) k
      = ∑ k ∈ range (n + 2), (T (n + 1) k + ((n : ℤ) + 1) * T n k) := by
    apply sum_congr rfl
    intro k hk
    exact T_rec n k (mem_range.mp hk)
  rw [h1, sum_add_distrib, ← mul_sum]
  have h2 : ∑ k ∈ range (n + 2), T n k = ∑ k ∈ range (n + 1), T n k := by
    rw [sum_range_succ, T_gt n (n + 1) (by omega), add_zero]
  rw [h2]

end OMA.P187044

theorem OMA.solution : type_of% @OMA.S_oeis_a187044.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 3 := ⟨n - 3, by omega⟩
  have t1 : N + 3 - 1 = N + 2 := by omega
  have t2 : N + 3 - 2 = N + 1 := by omega
  have t3 : N + 3 - 3 = N := by omega
  rw [t1, t2, t3]
  have k1 := OMA.P187044.key (N + 1)
  have k0 := OMA.P187044.key N
  push_cast at k1 ⊢
  linear_combination k1 - k0
