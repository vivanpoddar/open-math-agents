import OMAStatements.S_oeis_a081669
import Mathlib

open OMA.S_oeis_a081669 Finset

namespace OMA.P081669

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

/-- the summand of the central trinomial coefficient -/
def F (m k : ℕ) : ℚ := (m.choose (2 * k) : ℚ) * ((2 * k).choose k : ℚ)

lemma Fdown (m k : ℕ) : F m k * ((m : ℚ) + 1) = F (m + 1) k * ((m : ℚ) + 1 - 2 * k) := by
  have A1 := cdown m (2 * k)
  unfold F
  push_cast at A1 ⊢
  linear_combination (-((2 * k).choose k : ℚ)) * A1

lemma Fup (m k : ℕ) :
    F m (k + 1) * ((k : ℚ) + 1) ^ 2 = F m k * (((m : ℚ) - 2 * k) * ((m : ℚ) - 2 * k - 1)) := by
  have B1 := choose_rel m (2 * k)
  have B2 := choose_rel m (2 * k + 1)
  have B3 := cup (2 * k + 1) k
  have B4 := cdown (2 * k) k
  unfold F
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
  push_cast at B1 B2 B3 B4 ⊢
  have h : ((2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 2))
      * ((m.choose (2 * k + 1 + 1) : ℚ) * ((2 * k + 1 + 1).choose (k + 1) : ℚ) * ((k : ℚ) + 1) ^ 2
        - (m.choose (2 * k) : ℚ) * ((2 * k).choose k : ℚ) * (((m : ℚ) - 2 * k) * ((m : ℚ) - 2 * k - 1))) = 0 := by
    linear_combination
      (((2 * k + 1 + 1).choose (k + 1) : ℚ) * ((k : ℚ) + 1) ^ 2)
          * ((2 * (k : ℚ) + 1) * B2 + ((m : ℚ) - 2 * k - 1) * B1)
        + (((m : ℚ) - 2 * k - 1) * ((m : ℚ) - 2 * k) * (m.choose (2 * k) : ℚ))
          * (((k : ℚ) + 1) * B3 + (2 * (k : ℚ) + 2) * B4)
  have hne : ((2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 2)) ≠ 0 := by positivity
  have h' := (mul_eq_zero.mp h).resolve_left hne
  linear_combination h'

/-- the telescoping certificate -/
def Gc (N k : ℕ) : ℚ := (k : ℚ) ^ 2 * (-4) * F (N + 2) k / ((N : ℚ) + 2)

lemma alg (n k f2 f1 f0 g2 : ℚ) (hk : 0 ≤ k) (hn : 0 ≤ n)
    (d1 : f1 * (n + 1 + 1) = f2 * (n + 1 + 1 - 2 * k))
    (d0 : f0 * (n + 1) = f1 * (n + 1 - 2 * k))
    (u : g2 * (k + 1) ^ 2 = f2 * ((n + 2 - 2 * k) * (n + 2 - 2 * k - 1))) :
    (n + 2) * f2 - (2 * n + 3) * f1 - 3 * (n + 1) * f0
      = (k + 1) ^ 2 * (-4) * g2 / (n + 2) - k ^ 2 * (-4) * f2 / (n + 2) := by
  have h1 : n + 1 ≠ 0 := by positivity
  have h2 : n + 2 ≠ 0 := by positivity
  have e1 : f1 = f2 * (n + 2 - 2 * k) / (n + 2) := by
    field_simp
    linear_combination d1
  have e0 : f0 = f1 * (n + 1 - 2 * k) / (n + 1) := by
    field_simp
    linear_combination d0
  have eg : (k + 1) ^ 2 * (-4) * g2 = (-4) * (f2 * ((n + 2 - 2 * k) * (n + 2 - 2 * k - 1))) := by
    linear_combination (-4) * u
  rw [eg, e0, e1]
  field_simp
  ring

lemma term (N k : ℕ) :
    ((N : ℚ) + 2) * F (N + 2) k - (2 * (N : ℚ) + 3) * F (N + 1) k - 3 * ((N : ℚ) + 1) * F N k
      = Gc N (k + 1) - Gc N k := by
  have d1 := Fdown (N + 1) k
  have d0 := Fdown N k
  have u := Fup (N + 2) k
  unfold Gc
  push_cast at d1 d0 u ⊢
  exact alg N k _ _ _ _ (by positivity) (by positivity) d1 d0 u

/-- the three-term recurrence of the central trinomial coefficients, on extended sums -/
lemma tele (N K : ℕ) (hK : N + 2 < 2 * K) :
    ((N : ℚ) + 2) * ∑ k ∈ range K, F (N + 2) k - (2 * (N : ℚ) + 3) * ∑ k ∈ range K, F (N + 1) k
      - 3 * ((N : ℚ) + 1) * ∑ k ∈ range K, F N k = 0 := by
  rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib,
    sum_congr rfl (fun k _ => term N k), sum_range_sub (fun k => Gc N k)]
  have h0 : Gc N 0 = 0 := by
    unfold Gc
    simp
  have h1 : Gc N K = 0 := by
    unfold Gc F
    rw [Nat.choose_eq_zero_of_lt (by omega : N + 2 < 2 * K)]
    simp
  rw [h0, h1]
  ring

lemma a_eq (n K : ℕ) (hn : 1 ≤ n) (hK : n + 1 ≤ K) :
    (a n : ℚ) = 2 ^ n + ∑ k ∈ range K, F n k := by
  unfold a
  rw [if_neg (by omega)]
  push_cast
  congr 1
  apply sum_subset (range_subset_range.2 hK)
  intro k hk hk'
  simp only [mem_range, not_lt] at hk hk'
  rw [Nat.choose_eq_zero_of_lt (by omega : n < 2 * k)]
  simp

end OMA.P081669

theorem OMA.solution : type_of% @OMA.S_oeis_a081669.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 5 := ⟨n - 5, by omega⟩
  have t1 : N + 5 - 1 = N + 4 := by omega
  have t2 : N + 5 - 2 = N + 3 := by omega
  have t3 : N + 5 - 3 = N + 2 := by omega
  have t4 : N + 5 - 4 = N + 1 := by omega
  rw [t1, t2, t3, t4]
  have e5 := OMA.P081669.a_eq (N + 5) (N + 6) (by omega) (by omega)
  have e4 := OMA.P081669.a_eq (N + 4) (N + 6) (by omega) (by omega)
  have e3 := OMA.P081669.a_eq (N + 3) (N + 6) (by omega) (by omega)
  have e2 := OMA.P081669.a_eq (N + 2) (N + 6) (by omega) (by omega)
  have e1 := OMA.P081669.a_eq (N + 1) (N + 6) (by omega) (by omega)
  have T3 := OMA.P081669.tele (N + 3) (N + 6) (by omega)
  have T2 := OMA.P081669.tele (N + 2) (N + 6) (by omega)
  have T1 := OMA.P081669.tele (N + 1) (N + 6) (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at T3 T2 T1
  push_cast at T3 T2 T1
  have key : ((N : ℚ) + 5) * (a (N + 5) : ℚ) + (-6 * ((N : ℚ) + 5) + 5) * (a (N + 4) : ℚ)
      + (9 * ((N : ℚ) + 5) - 17) * (a (N + 3) : ℚ) + 4 * (((N : ℚ) + 5) - 1) * (a (N + 2) : ℚ)
      + 12 * (-((N : ℚ) + 5) + 3) * (a (N + 1) : ℚ) = 0 := by
    rw [e5, e4, e3, e2, e1]
    linear_combination T3 - 4 * T2 + 4 * T1
  exact_mod_cast key
