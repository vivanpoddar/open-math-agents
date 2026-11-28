import OMAStatements.S_oeis_a202856
import Mathlib

open OMA.S_oeis_a202856 Finset

namespace OMA.P202856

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

lemma cat_rel (j : ℕ) : ((j : ℚ) + 2) * (catalan (j + 1) : ℚ) = (4 * (j : ℚ) + 2) * (catalan j : ℚ) := by
  have h1 := succ_mul_catalan_eq_centralBinom (j + 1)
  have h2 := succ_mul_catalan_eq_centralBinom j
  have h3 := Nat.succ_mul_centralBinom_succ j
  have q1 : (((j + 1 + 1) * catalan (j + 1) : ℕ) : ℚ) = ((j + 1).centralBinom : ℚ) := by rw [h1]
  have q2 : (((j + 1) * catalan j : ℕ) : ℚ) = (j.centralBinom : ℚ) := by rw [h2]
  have q3 : (((j + 1) * (j + 1).centralBinom : ℕ) : ℚ) = ((2 * (2 * j + 1) * j.centralBinom : ℕ) : ℚ) := by
    rw [h3]
  push_cast at q1 q2 q3
  have h : ((j : ℚ) + 1) * (((j : ℚ) + 2) * (catalan (j + 1) : ℚ) - (4 * (j : ℚ) + 2) * (catalan j : ℚ)) = 0 := by
    linear_combination ((j : ℚ) + 1) * q1 + q3 - (2 * (2 * (j : ℚ) + 1)) * q2
  have hne : ((j : ℚ) + 1) ≠ 0 := by positivity
  have h' := (mul_eq_zero.mp h).resolve_left hne
  linear_combination h'

/-- the summand, indexed by j with k = 2j -/
noncomputable def F (m j : ℕ) : ℚ := (m.choose (2 * j) : ℚ) * ((2 : ℚ) ^ m / 4 ^ j) * (catalan j : ℚ) ^ 2

lemma Fdown (m j : ℕ) : F m j * (2 * ((m : ℚ) + 1)) = F (m + 1) j * ((m : ℚ) + 1 - 2 * j) := by
  have A1 := cdown m (2 * j)
  unfold F
  rw [pow_succ]
  push_cast at A1 ⊢
  linear_combination (-(2 * ((2 : ℚ) ^ m / 4 ^ j) * (catalan j : ℚ) ^ 2)) * A1

lemma Fup (m j : ℕ) :
    F m (j + 1) * (2 * ((j : ℚ) + 1) * ((j : ℚ) + 2) ^ 2)
      = F m j * (((m : ℚ) - 2 * j) * ((m : ℚ) - 2 * j - 1) * (2 * (j : ℚ) + 1)) := by
  have B1 := choose_rel m (2 * j)
  have B2 := choose_rel m (2 * j + 1)
  have R := cat_rel j
  unfold F
  rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
  have e : (2 : ℚ) ^ m / 4 ^ (j + 1) = (2 : ℚ) ^ m / 4 ^ j / 4 := by
    rw [pow_succ, div_mul_eq_div_div]
  rw [e]
  push_cast at B1 B2 ⊢
  have hx : (2 * (j : ℚ) + 1) * (2 * (j : ℚ) + 2) * (m.choose (2 * j + 1 + 1) : ℚ)
      = ((m : ℚ) - 2 * j - 1) * ((m : ℚ) - 2 * j) * (m.choose (2 * j) : ℚ) := by
    linear_combination (2 * (j : ℚ) + 1) * B2 + ((m : ℚ) - 2 * j - 1) * B1
  have hc : (((j : ℚ) + 2) * (catalan (j + 1) : ℚ)) ^ 2 = ((4 * (j : ℚ) + 2) * (catalan j : ℚ)) ^ 2 := by
    rw [R]
  linear_combination
    ((m.choose (2 * j + 1 + 1) : ℚ) * ((2 : ℚ) ^ m / 4 ^ j / 4) * 2 * ((j : ℚ) + 1)) * hc
      + ((2 * (j : ℚ) + 1) * ((2 : ℚ) ^ m / 4 ^ j) * (catalan j : ℚ) ^ 2) * hx

/-- the telescoping certificate -/
noncomputable def Gc (N j : ℕ) : ℚ :=
  2 * (j : ℚ) * ((j : ℚ) + 1) ^ 2 * (-4) * F (N + 3) j / ((N : ℚ) + 3)

lemma alg (n j f3 f2 f1 f0 g3 : ℚ) (hj : 0 ≤ j) (hn : 0 ≤ n)
    (d2 : f2 * (2 * (n + 2 + 1)) = f3 * (n + 2 + 1 - 2 * j))
    (d1 : f1 * (2 * (n + 1 + 1)) = f2 * (n + 1 + 1 - 2 * j))
    (d0 : f0 * (2 * (n + 1)) = f1 * (n + 1 - 2 * j))
    (u : g3 * (2 * (j + 1) * (j + 2) ^ 2) = f3 * ((n + 3 - 2 * j) * (n + 3 - 2 * j - 1) * (2 * j + 1))) :
    (n + 3 + 2) ^ 2 * f3 + 2 * (-3 * (n + 3) ^ 2 - 5 * (n + 3) - 1) * f2
        - 4 * (n + 3 - 1) * (n + 3 - 5) * f1 + 24 * (n + 3 - 1) * (n + 3 - 2) * f0
      = 2 * (j + 1) * (j + 1 + 1) ^ 2 * (-4) * g3 / (n + 3) - 2 * j * (j + 1) ^ 2 * (-4) * f3 / (n + 3) := by
  have h1 : n + 1 ≠ 0 := by positivity
  have h2 : n + 2 ≠ 0 := by positivity
  have h3 : n + 3 ≠ 0 := by positivity
  have e2 : f2 = f3 * (n + 3 - 2 * j) / (2 * (n + 3)) := by
    field_simp
    linear_combination d2
  have e1 : f1 = f2 * (n + 2 - 2 * j) / (2 * (n + 2)) := by
    field_simp
    linear_combination d1
  have e0 : f0 = f1 * (n + 1 - 2 * j) / (2 * (n + 1)) := by
    field_simp
    linear_combination d0
  have eg : 2 * (j + 1) * (j + 1 + 1) ^ 2 * (-4) * g3
      = (-4) * (f3 * ((n + 3 - 2 * j) * (n + 3 - 2 * j - 1) * (2 * j + 1))) := by
    linear_combination (-4) * u
  rw [eg, e0, e1, e2]
  field_simp
  ring

lemma term (N j : ℕ) :
    ((N : ℚ) + 3 + 2) ^ 2 * F (N + 3) j + 2 * (-3 * ((N : ℚ) + 3) ^ 2 - 5 * ((N : ℚ) + 3) - 1) * F (N + 2) j
        - 4 * ((N : ℚ) + 3 - 1) * ((N : ℚ) + 3 - 5) * F (N + 1) j
        + 24 * ((N : ℚ) + 3 - 1) * ((N : ℚ) + 3 - 2) * F N j
      = Gc N (j + 1) - Gc N j := by
  have d2 := Fdown (N + 2) j
  have d1 := Fdown (N + 1) j
  have d0 := Fdown N j
  have u := Fup (N + 3) j
  unfold Gc
  push_cast at d2 d1 d0 u ⊢
  exact alg N j _ _ _ _ _ (by positivity) (by positivity) d2 d1 d0 u

lemma tele (N K : ℕ) (hK : N + 3 < 2 * K) :
    ((N : ℚ) + 3 + 2) ^ 2 * ∑ j ∈ range K, F (N + 3) j
        + 2 * (-3 * ((N : ℚ) + 3) ^ 2 - 5 * ((N : ℚ) + 3) - 1) * ∑ j ∈ range K, F (N + 2) j
        - 4 * ((N : ℚ) + 3 - 1) * ((N : ℚ) + 3 - 5) * ∑ j ∈ range K, F (N + 1) j
        + 24 * ((N : ℚ) + 3 - 1) * ((N : ℚ) + 3 - 2) * ∑ j ∈ range K, F N j = 0 := by
  rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib,
    sum_congr rfl (fun j _ => term N j), sum_range_sub (fun j => Gc N j)]
  have h0 : Gc N 0 = 0 := by
    unfold Gc
    simp
  have h1 : Gc N K = 0 := by
    unfold Gc F
    rw [Nat.choose_eq_zero_of_lt (by omega : N + 3 < 2 * K)]
    simp
  rw [h0, h1]
  ring

lemma sum_pairs (f : ℕ → ℚ) (K : ℕ) :
    ∑ k ∈ range (2 * K), f k = ∑ j ∈ range K, (f (2 * j) + f (2 * j + 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    ring

lemma c_even (j : ℕ) : c (2 * j) = (catalan j : ℤ) := by
  unfold c
  rw [if_pos (by omega), Nat.mul_div_cancel_left j (by norm_num)]

lemma c_odd (j : ℕ) : c (2 * j + 1) = 0 := by
  unfold c
  rw [if_neg (by omega)]

lemma a_eq (n K : ℕ) (hK : n + 1 ≤ 2 * K) : (a n : ℚ) = ∑ j ∈ range K, F n j := by
  unfold a
  push_cast
  have ext : ∑ k ∈ range (n + 1), (n.choose k : ℚ) * 2 ^ (n - k) * (c k : ℚ) ^ 2
      = ∑ k ∈ range (2 * K), (n.choose k : ℚ) * 2 ^ (n - k) * (c k : ℚ) ^ 2 := by
    apply sum_subset (range_subset_range.2 hK)
    intro k hk hk'
    simp only [mem_range, not_lt] at hk hk'
    rw [Nat.choose_eq_zero_of_lt (by omega : n < k)]
    simp
  rw [ext, sum_pairs]
  apply sum_congr rfl
  intro j _
  rw [c_even, c_odd]
  unfold F
  rcases le_or_gt (2 * j) n with h | h
  · have hp : (2 : ℚ) ^ (n - 2 * j) = (2 : ℚ) ^ n / 4 ^ j := by
      rw [pow_sub₀ (2 : ℚ) (by norm_num) h, pow_mul]
      norm_num
      rfl
    rw [hp]
    push_cast
    ring
  · rw [Nat.choose_eq_zero_of_lt h]
    simp

end OMA.P202856

theorem OMA.solution : type_of% @OMA.S_oeis_a202856.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 3 := ⟨n - 3, by omega⟩
  have t1 : N + 3 - 1 = N + 2 := by omega
  have t2 : N + 3 - 2 = N + 1 := by omega
  have t3 : N + 3 - 3 = N := by omega
  rw [t1, t2, t3]
  have e3 := OMA.P202856.a_eq (N + 3) (N + 4) (by omega)
  have e2 := OMA.P202856.a_eq (N + 2) (N + 4) (by omega)
  have e1 := OMA.P202856.a_eq (N + 1) (N + 4) (by omega)
  have e0 := OMA.P202856.a_eq N (N + 4) (by omega)
  have T := OMA.P202856.tele N (N + 4) (by omega)
  have key : (((N : ℚ) + 3) + 2) ^ 2 * (a (N + 3) : ℚ)
      + 2 * (-3 * ((N : ℚ) + 3) ^ 2 - 5 * ((N : ℚ) + 3) - 1) * (a (N + 2) : ℚ)
      - 4 * (((N : ℚ) + 3) - 1) * (((N : ℚ) + 3) - 5) * (a (N + 1) : ℚ)
      + 24 * (((N : ℚ) + 3) - 1) * (((N : ℚ) + 3) - 2) * (a N : ℚ) = 0 := by
    rw [e3, e2, e1, e0]
    linear_combination T
  exact_mod_cast key
