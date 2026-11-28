import OMAStatements.S_oeis_a081798
import Mathlib

open OMA.S_oeis_a081798 Finset

namespace OMA.P

lemma choose_rel (n k : ℕ) :
    ((k : ℚ) + 1) * (n.choose (k + 1) : ℚ) = ((n : ℚ) - k) * (n.choose k : ℚ) := by
  rcases le_or_gt k n with h | h
  · have h1 := Nat.choose_succ_right_eq n k
    have h2 : ((n.choose (k + 1) * (k + 1) : ℕ) : ℚ) = ((n.choose k * (n - k) : ℕ) : ℚ) := by
      rw [h1]
    push_cast [Nat.cast_sub h] at h2
    linear_combination h2
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : n < k + 1)]
    simp

lemma cdown (m k : ℕ) :
    ((m : ℚ) + 1 - k) * ((m + 1).choose k : ℚ) = ((m : ℚ) + 1) * (m.choose k : ℚ) := by
  rcases le_or_gt k (m + 1) with h | h
  · have h1 := Nat.choose_mul_succ_eq m k
    have h2 : ((m.choose k * (m + 1) : ℕ) : ℚ) = (((m + 1).choose k * (m + 1 - k) : ℕ) : ℚ) := by
      rw [h1]
    push_cast [Nat.cast_sub h] at h2
    linear_combination -h2
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : m < k)]
    simp

lemma cup (m k : ℕ) :
    ((k : ℚ) + 1) * ((m + 1).choose (k + 1) : ℚ) = ((m : ℚ) + 1) * (m.choose k : ℚ) := by
  have h1 := Nat.add_one_mul_choose_eq m k
  have h2 : (((m + 1) * m.choose k : ℕ) : ℚ) = (((m + 1).choose (k + 1) * (k + 1) : ℕ) : ℚ) := by
    rw [h1]
  push_cast at h2
  linear_combination -h2

/-- the summand -/
def F (m k : ℕ) : ℚ := (m.choose k : ℚ) * ((m + k).choose k : ℚ) * ((m + 2 * k).choose k : ℚ)

lemma Fdown (m k : ℕ) :
    F m k * ((m : ℚ) + 2 * k + 1) = F (m + 1) k * ((m : ℚ) + 1 - k) := by
  have A1 := cdown m k
  have A2 := cdown (m + k) k
  have A3 := cdown (m + 2 * k) k
  unfold F
  rw [show m + 1 + k = m + k + 1 by omega, show m + 1 + 2 * k = m + 2 * k + 1 by omega]
  push_cast at A2 A3
  have hK : (((m : ℚ) + 1) * ((m : ℚ) + k + 1)) ≠ 0 := by positivity
  apply mul_left_cancel₀ hK
  linear_combination
    (-((((m : ℚ) + 1) * ((m + k + 1).choose k : ℚ)) * (((m : ℚ) + k + 1) * ((m + 2 * k + 1).choose k : ℚ)))) * A1
    - ((((m : ℚ) + 1) * (m.choose k : ℚ)) * (((m : ℚ) + k + 1) * ((m + 2 * k + 1).choose k : ℚ))) * A2
    - ((((m : ℚ) + 1) * (m.choose k : ℚ)) * (((m : ℚ) + k + 1) * ((m + k).choose k : ℚ))) * A3

lemma Fup (m k : ℕ) :
    F m (k + 1) * ((k : ℚ) + 1) ^ 3
      = F m k * ((m : ℚ) + 2 * k + 1) * ((m : ℚ) + 2 * k + 2) * ((m : ℚ) - k) := by
  have B1 := choose_rel m k
  have B2 := cup (m + k) k
  have B3 := cup (m + 2 * k + 1) k
  have B4 := cdown (m + 2 * k) k
  unfold F
  rw [show m + (k + 1) = m + k + 1 by omega, show m + 2 * (k + 1) = m + 2 * k + 1 + 1 by omega]
  push_cast at B2 B3 B4
  have hK : ((m : ℚ) + k + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ hK
  linear_combination
    (((m : ℚ) + k + 1) * ((((k : ℚ) + 1) * ((m + k + 1).choose (k + 1) : ℚ)) * (((k : ℚ) + 1) * ((m + 2 * k + 1 + 1).choose (k + 1) : ℚ)))) * B1
    + (((m : ℚ) + k + 1) * ((((m : ℚ) - k) * (m.choose k : ℚ)) * (((k : ℚ) + 1) * ((m + 2 * k + 1 + 1).choose (k + 1) : ℚ)))) * B2
    + (((m : ℚ) + k + 1) * ((((m : ℚ) - k) * (m.choose k : ℚ)) * (((m : ℚ) + k + 1) * ((m + k).choose k : ℚ)))) * B3
    + ((((m : ℚ) - k) * (m.choose k : ℚ)) * (((m : ℚ) + k + 1) * ((m + k).choose k : ℚ)) * ((m : ℚ) + 2 * k + 2)) * B4

def Pn (n : ℚ) : ℚ := -81 * n ^ 3 - 540 * n ^ 2 - 1179 * n - 840

/-- the telescoping certificate -/
def Gc (n k : ℕ) : ℚ := Pn n * (k : ℚ) ^ 3 * F (n + 3) k
  / (((n : ℚ) + 2 * k + 1) * ((n : ℚ) + 2 * k + 2) * ((n : ℚ) + 2 * k + 3))

lemma alg (n k f3 f2 f1 f0 g3 : ℚ) (hk : 0 ≤ k) (hn : 0 ≤ n)
    (d2 : f2 * (n + 2 + 2 * k + 1) = f3 * (n + 2 + 1 - k))
    (d1 : f1 * (n + 1 + 2 * k + 1) = f2 * (n + 1 + 1 - k))
    (d0 : f0 * (n + 2 * k + 1) = f1 * (n + 1 - k))
    (u : g3 * (k + 1) ^ 3 = f3 * (n + 3 + 2 * k + 1) * (n + 3 + 2 * k + 2) * (n + 3 - k)) :
    (n + 3) ^ 2 * (3 * (n + 3) - 4) * f3
      - (3 * (n + 3) - 2) * (30 * (n + 3) ^ 2 - 50 * (n + 3) + 13) * f2
      + (9 * (n + 3) ^ 3 - 30 * (n + 3) ^ 2 + 29 * (n + 3) - 6) * f1
      - (3 * (n + 3) - 1) * ((n + 3) - 2) ^ 2 * f0
      = Pn n * (k + 1) ^ 3 * g3 / ((n + 2 * (k + 1) + 1) * (n + 2 * (k + 1) + 2) * (n + 2 * (k + 1) + 3))
        - Pn n * k ^ 3 * f3 / ((n + 2 * k + 1) * (n + 2 * k + 2) * (n + 2 * k + 3)) := by
  have h1 : n + 2 * k + 1 ≠ 0 := by positivity
  have h2 : n + 2 * k + 2 ≠ 0 := by positivity
  have h3 : n + 2 * k + 3 ≠ 0 := by positivity
  have h4 : n + 2 * k + 4 ≠ 0 := by positivity
  have h5 : n + 2 * k + 5 ≠ 0 := by positivity
  have hk1 : k + 1 ≠ 0 := by positivity
  have e2 : f2 = f3 * (n + 3 - k) / (n + 2 * k + 3) := by
    field_simp
    linear_combination d2
  have e1 : f1 = f2 * (n + 2 - k) / (n + 2 * k + 2) := by
    field_simp
    linear_combination d1
  have e0 : f0 = f1 * (n + 1 - k) / (n + 2 * k + 1) := by
    field_simp
    linear_combination d0
  have eg : g3 = f3 * (n + 2 * k + 4) * (n + 2 * k + 5) * (n + 3 - k) / (k + 1) ^ 3 := by
    field_simp
    linear_combination u
  rw [eg, e0, e1, e2]
  unfold Pn
  field_simp
  ring

lemma term (n k : ℕ) :
    ((n : ℚ) + 3) ^ 2 * (3 * ((n : ℚ) + 3) - 4) * F (n + 3) k
      - (3 * ((n : ℚ) + 3) - 2) * (30 * ((n : ℚ) + 3) ^ 2 - 50 * ((n : ℚ) + 3) + 13) * F (n + 2) k
      + (9 * ((n : ℚ) + 3) ^ 3 - 30 * ((n : ℚ) + 3) ^ 2 + 29 * ((n : ℚ) + 3) - 6) * F (n + 1) k
      - (3 * ((n : ℚ) + 3) - 1) * (((n : ℚ) + 3) - 2) ^ 2 * F n k
      = Gc n (k + 1) - Gc n k := by
  have d2 := Fdown (n + 2) k
  have d1 := Fdown (n + 1) k
  have d0 := Fdown n k
  have u := Fup (n + 3) k
  unfold Gc
  push_cast at d2 d1 u ⊢
  exact alg n k _ _ _ _ _ (by positivity) (by positivity) d2 d1 d0 u

lemma a_eq (m K : ℕ) (h : m + 1 ≤ K) : ((a m : ℤ) : ℚ) = ∑ k ∈ range K, F m k := by
  unfold a
  push_cast
  show ∑ k ∈ range (m + 1), F m k = ∑ k ∈ range K, F m k
  apply sum_subset (range_subset_range.2 h)
  intro k hk hk'
  simp only [mem_range, not_lt] at hk hk'
  unfold F
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  simp

/-- the third-order recurrence -/
lemma L3 (n : ℕ) :
    ((n : ℚ) + 3) ^ 2 * (3 * ((n : ℚ) + 3) - 4) * ((a (n + 3) : ℤ) : ℚ)
      - (3 * ((n : ℚ) + 3) - 2) * (30 * ((n : ℚ) + 3) ^ 2 - 50 * ((n : ℚ) + 3) + 13) * ((a (n + 2) : ℤ) : ℚ)
      + (9 * ((n : ℚ) + 3) ^ 3 - 30 * ((n : ℚ) + 3) ^ 2 + 29 * ((n : ℚ) + 3) - 6) * ((a (n + 1) : ℤ) : ℚ)
      - (3 * ((n : ℚ) + 3) - 1) * (((n : ℚ) + 3) - 2) ^ 2 * ((a n : ℤ) : ℚ) = 0 := by
  rw [a_eq (n + 3) (n + 5) (by omega), a_eq (n + 2) (n + 5) (by omega),
    a_eq (n + 1) (n + 5) (by omega), a_eq n (n + 5) (by omega)]
  rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib,
    sum_congr rfl (fun k _ => term n k), sum_range_sub (fun k => Gc n k)]
  have h0 : Gc n 0 = 0 := by
    unfold Gc
    simp
  have h1 : Gc n (n + 5) = 0 := by
    unfold Gc F
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  rw [h0, h1, sub_zero]

end OMA.P

open OMA.P in
theorem OMA.solution : type_of% @OMA.S_oeis_a081798.main := by
  constructor
  · intro n hn
    obtain ⟨N, rfl⟩ : ∃ N, n = N + 3 := ⟨n - 3, by omega⟩
    have t1 : N + 3 - 1 = N + 2 := by omega
    have t2 : N + 3 - 2 = N + 1 := by omega
    have t3 : N + 3 - 3 = N := by omega
    rw [t1, t2, t3]
    have h := L3 N
    have key : ((((N + 3 : ℕ) : ℤ) ^ 2 * (3 * ((N + 3 : ℕ) : ℤ) - 4) * a (N + 3)
        - (3 * ((N + 3 : ℕ) : ℤ) - 2) * (30 * ((N + 3 : ℕ) : ℤ) ^ 2 - 50 * ((N + 3 : ℕ) : ℤ) + 13) * a (N + 2)
        + (9 * ((N + 3 : ℕ) : ℤ) ^ 3 - 30 * ((N + 3 : ℕ) : ℤ) ^ 2 + 29 * ((N + 3 : ℕ) : ℤ) - 6) * a (N + 1)
        - (3 * ((N + 3 : ℕ) : ℤ) - 1) * (((N + 3 : ℕ) : ℤ) - 2) ^ 2 * a N : ℤ) : ℚ) = 0 := by
      push_cast
      linear_combination h
    exact_mod_cast key
  · intro n hn
    obtain ⟨N, rfl⟩ : ∃ N, n = N + 4 := ⟨n - 4, by omega⟩
    have t1 : N + 4 - 1 = N + 3 := by omega
    have t2 : N + 4 - 2 = N + 2 := by omega
    have t3 : N + 4 - 3 = N + 1 := by omega
    have t4 : N + 4 - 4 = N := by omega
    rw [t1, t2, t3, t4]
    have h1 := L3 (N + 1)
    have h0 := L3 N
    have key : ((((N + 4 : ℕ) : ℤ) ^ 2 * a (N + 4)
        + (-28 * ((N + 4 : ℕ) : ℤ) ^ 2 + 24 * ((N + 4 : ℕ) : ℤ) - 3) * a (N + 3)
        + 3 * (-19 * ((N + 4 : ℕ) : ℤ) ^ 2 + 78 * ((N + 4 : ℕ) : ℤ) - 77) * a (N + 2)
        + (5 * ((N + 4 : ℕ) : ℤ) - 12) * (((N + 4 : ℕ) : ℤ) - 3) * a (N + 1)
        - 2 * (((N + 4 : ℕ) : ℤ) - 3) ^ 2 * a N : ℤ) : ℚ) = 0 := by
      have hN : (0 : ℚ) ≤ (N : ℚ) := Nat.cast_nonneg N
      have hK : (3 * ((N : ℚ) + 4) - 4) ≠ 0 := ne_of_gt (by linarith)
      apply mul_left_cancel₀ hK
      push_cast at h1 ⊢
      linear_combination h1 + 2 * h0
    exact_mod_cast key
