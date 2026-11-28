import OMAStatements.S_oeis_a129833
import Mathlib

open OMA.S_oeis_a129833 Finset

namespace OMA.P129833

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
def F (m k : ℕ) : ℚ := ((m + 1).choose (k + 1) : ℚ) * (m.choose k : ℚ) * (k.factorial : ℚ)

lemma Fdown (m k : ℕ) :
    F m k * (((m : ℚ) + 1) * ((m : ℚ) + 2)) = F (m + 1) k * ((m : ℚ) + 1 - k) ^ 2 := by
  have A1 := cdown (m + 1) (k + 1)
  have A2 := cdown m k
  unfold F
  push_cast at A1 A2 ⊢
  linear_combination
    (-((k.factorial : ℚ) * ((m : ℚ) + 1 - k) * ((m + 1).choose k : ℚ))) * A1
      + (-((k.factorial : ℚ) * ((m : ℚ) + 2) * ((m + 1).choose (k + 1) : ℚ))) * A2

lemma Fup (m k : ℕ) :
    F m (k + 1) * (((k : ℚ) + 1) * ((k : ℚ) + 2))
      = F m k * (((k : ℚ) + 1) * ((m : ℚ) - k) ^ 2) := by
  have B1 := choose_rel (m + 1) (k + 1)
  have B2 := choose_rel m k
  unfold F
  rw [Nat.factorial_succ]
  push_cast at B1 B2 ⊢
  linear_combination
    (((k : ℚ) + 1) * (k.factorial : ℚ) * ((k : ℚ) + 1) * (m.choose (k + 1) : ℚ)) * B1
      + (((k : ℚ) + 1) * (k.factorial : ℚ) * ((m : ℚ) - k) * ((m + 1).choose (k + 1) : ℚ)) * B2

/-- numerator polynomial of the certificate -/
def Pp (n k : ℚ) : ℚ := 2 * n ^ 5 - 5 * n ^ 4 * k + 20 * n ^ 4 + 4 * n ^ 3 * k ^ 2 - 42 * n ^ 3 * k + 74 * n ^ 3 - n ^ 2 * k ^ 3 + 25 * n ^ 2 * k ^ 2 - 122 * n ^ 2 * k + 131 * n ^ 2 - 4 * n * k ^ 3 + 44 * n * k ^ 2 - 144 * n * k + 134 * n - 2 * k ^ 3 + 18 * k ^ 2 - 61 * k + 87

/-- the telescoping certificate -/
def Gc (N k : ℕ) : ℚ :=
  Pp N k * ((k : ℚ) * ((k : ℚ) + 1) * F (N + 3) k) / (((N : ℚ) + 3) ^ 2 * ((N : ℚ) + 4))

lemma alg (n k f3 f2 f1 f0 g3 : ℚ) (hk : 0 ≤ k) (hn : 0 ≤ n)
    (d2 : f2 * ((n + 2 + 1) * (n + 2 + 2)) = f3 * (n + 2 + 1 - k) ^ 2)
    (d1 : f1 * ((n + 1 + 1) * (n + 1 + 2)) = f2 * (n + 1 + 1 - k) ^ 2)
    (d0 : f0 * ((n + 1) * (n + 2)) = f1 * (n + 1 - k) ^ 2)
    (u : g3 * ((k + 1) * (k + 2)) = f3 * ((k + 1) * (n + 3 - k) ^ 2)) :
    (n ^ 3 + 6 * n ^ 2 + 7 * n - 4) * f3 + (-2 * n ^ 4 - 19 * n ^ 3 - 57 * n ^ 2 - 48 * n + 18) * f2 + (n ^ 5 + 12 * n ^ 4 + 54 * n ^ 3 + 108 * n ^ 2 + 83 * n + 6) * f1 + (-n ^ 5 - 9 * n ^ 4 - 30 * n ^ 3 - 46 * n ^ 2 - 32 * n - 8) * f0
      = Pp n (k + 1) * ((k + 1) * (k + 1 + 1) * g3) / ((n + 3) ^ 2 * (n + 4))
        - Pp n k * (k * (k + 1) * f3) / ((n + 3) ^ 2 * (n + 4)) := by
  have h1 : n + 1 ≠ 0 := by positivity
  have h2 : n + 2 ≠ 0 := by positivity
  have h3 : n + 3 ≠ 0 := by positivity
  have h4 : n + 4 ≠ 0 := by positivity
  have e2 : f2 = f3 * (n + 3 - k) ^ 2 / ((n + 3) * (n + 4)) := by
    field_simp
    linear_combination d2
  have e1 : f1 = f2 * (n + 2 - k) ^ 2 / ((n + 2) * (n + 3)) := by
    field_simp
    linear_combination d1
  have e0 : f0 = f1 * (n + 1 - k) ^ 2 / ((n + 1) * (n + 2)) := by
    field_simp
    linear_combination d0
  have eg : (k + 1) * (k + 1 + 1) * g3 = f3 * ((k + 1) * (n + 3 - k) ^ 2) := by
    linear_combination u
  rw [eg, e0, e1, e2]
  unfold Pp
  field_simp
  ring

lemma term (N k : ℕ) :
    ((N : ℚ) ^ 3 + 6 * (N : ℚ) ^ 2 + 7 * (N : ℚ) - 4) * F (N + 3) k + (-2 * (N : ℚ) ^ 4 - 19 * (N : ℚ) ^ 3 - 57 * (N : ℚ) ^ 2 - 48 * (N : ℚ) + 18) * F (N + 2) k + ((N : ℚ) ^ 5 + 12 * (N : ℚ) ^ 4 + 54 * (N : ℚ) ^ 3 + 108 * (N : ℚ) ^ 2 + 83 * (N : ℚ) + 6) * F (N + 1) k + (-(N : ℚ) ^ 5 - 9 * (N : ℚ) ^ 4 - 30 * (N : ℚ) ^ 3 - 46 * (N : ℚ) ^ 2 - 32 * (N : ℚ) - 8) * F N k
      = Gc N (k + 1) - Gc N k := by
  have d2 := Fdown (N + 2) k
  have d1 := Fdown (N + 1) k
  have d0 := Fdown N k
  have u := Fup (N + 3) k
  unfold Gc
  push_cast at d2 d1 d0 u ⊢
  exact alg N k _ _ _ _ _ (by positivity) (by positivity) d2 d1 d0 u

lemma tele (N K : ℕ) (hK : N + 3 < K) :
    ((N : ℚ) ^ 3 + 6 * (N : ℚ) ^ 2 + 7 * (N : ℚ) - 4) * ∑ k ∈ range K, F (N + 3) k + (-2 * (N : ℚ) ^ 4 - 19 * (N : ℚ) ^ 3 - 57 * (N : ℚ) ^ 2 - 48 * (N : ℚ) + 18) * ∑ k ∈ range K, F (N + 2) k
      + ((N : ℚ) ^ 5 + 12 * (N : ℚ) ^ 4 + 54 * (N : ℚ) ^ 3 + 108 * (N : ℚ) ^ 2 + 83 * (N : ℚ) + 6) * ∑ k ∈ range K, F (N + 1) k + (-(N : ℚ) ^ 5 - 9 * (N : ℚ) ^ 4 - 30 * (N : ℚ) ^ 3 - 46 * (N : ℚ) ^ 2 - 32 * (N : ℚ) - 8) * ∑ k ∈ range K, F N k = 0 := by
  rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
    sum_congr rfl (fun k _ => term N k), sum_range_sub (fun k => Gc N k)]
  have h0 : Gc N 0 = 0 := by
    unfold Gc
    simp
  have h1 : Gc N K = 0 := by
    unfold Gc F
    rw [Nat.choose_eq_zero_of_lt (by omega : N + 3 < K)]
    simp
  rw [h0, h1]
  ring

lemma a_eq (n K : ℕ) (hK : n + 1 ≤ K) : (a n : ℚ) = ∑ k ∈ range K, F n k := by
  unfold a
  push_cast
  apply sum_subset (range_subset_range.2 hK)
  intro k hk hk'
  simp only [mem_range, not_lt] at hk hk'
  rw [Nat.choose_eq_zero_of_lt (by omega : n < k)]
  simp

/-- the recurrence of order 3, with the index shifted -/
lemma rec3 (N : ℕ) :
    (((N : ℤ) + 3) + 1) * (((N : ℤ) + 3) ^ 2 - 4 * ((N : ℤ) + 3) + 2) * a (N + 3)
      - ((N : ℤ) + 3) * (2 * ((N : ℤ) + 3) ^ 3 - 5 * ((N : ℤ) + 3) ^ 2 - 6 * ((N : ℤ) + 3) + 3) * a (N + 2)
      + ((N : ℤ) + 3) * (((N : ℤ) + 3) - 1) * (((N : ℤ) + 3) ^ 3 - 2 * ((N : ℤ) + 3) ^ 2 - 2 * ((N : ℤ) + 3) - 2)
          * a (N + 1)
      - (((N : ℤ) + 3) - 2) * (((N : ℤ) + 3) ^ 2 - 2 * ((N : ℤ) + 3) - 1) * (((N : ℤ) + 3) - 1) ^ 2 * a N = 0 := by
  have e3 := a_eq (N + 3) (N + 4) (by omega)
  have e2 := a_eq (N + 2) (N + 4) (by omega)
  have e1 := a_eq (N + 1) (N + 4) (by omega)
  have e0 := a_eq N (N + 4) (by omega)
  have T := tele N (N + 4) (by omega)
  have key : ((((N : ℚ) + 3) + 1) * (((N : ℚ) + 3) ^ 2 - 4 * ((N : ℚ) + 3) + 2) * (a (N + 3) : ℚ)
      - ((N : ℚ) + 3) * (2 * ((N : ℚ) + 3) ^ 3 - 5 * ((N : ℚ) + 3) ^ 2 - 6 * ((N : ℚ) + 3) + 3) * (a (N + 2) : ℚ)
      + ((N : ℚ) + 3) * (((N : ℚ) + 3) - 1) * (((N : ℚ) + 3) ^ 3 - 2 * ((N : ℚ) + 3) ^ 2 - 2 * ((N : ℚ) + 3) - 2)
          * (a (N + 1) : ℚ)
      - (((N : ℚ) + 3) - 2) * (((N : ℚ) + 3) ^ 2 - 2 * ((N : ℚ) + 3) - 1) * (((N : ℚ) + 3) - 1) ^ 2 * (a N : ℚ)) = 0 := by
    rw [e3, e2, e1, e0]
    linear_combination T
  exact_mod_cast key

lemma sq_ne_two (z : ℤ) : z ^ 2 - 2 ≠ 0 := by
  intro h
  have h1 : -2 < z := by nlinarith
  have h2 : z < 2 := by nlinarith
  interval_cases z <;> simp_all

end OMA.P129833

theorem OMA.solution : type_of% @OMA.S_oeis_a129833.main := by
  constructor
  · intro n hn
    obtain ⟨N, rfl⟩ : ∃ N, n = N + 5 := ⟨n - 5, by omega⟩
    have t1 : N + 5 - 1 = N + 4 := by omega
    have t2 : N + 5 - 2 = N + 3 := by omega
    have t3 : N + 5 - 3 = N + 2 := by omega
    have t4 : N + 5 - 4 = N + 1 := by omega
    have t5 : N + 5 - 5 = N := by omega
    rw [t1, t2, t3, t4, t5]
    have R2 := OMA.P129833.rec3 (N + 2)
    have R1 := OMA.P129833.rec3 (N + 1)
    have R0 := OMA.P129833.rec3 N
    simp only [Nat.add_assoc, Nat.reduceAdd] at R2 R1 R0
    push_cast at R2 R1 R0 ⊢
    have q1 := OMA.P129833.sq_ne_two ((N : ℤ) + 3)
    have q2 := OMA.P129833.sq_ne_two ((N : ℤ) + 2)
    have h : ((((N : ℤ) + 3) ^ 2 - 2) * (((N : ℤ) + 2) ^ 2 - 2))
        * (((N : ℤ) + 5 + 1) * a (N + 5) - ((N : ℤ) + 5) * (2 * ((N : ℤ) + 5) + 5) * a (N + 4)
          + ((N : ℤ) + 5 - 1) * (((N : ℤ) + 5) ^ 2 + 6 * ((N : ℤ) + 5) + 3) * a (N + 3)
          - ((N : ℤ) + 5 - 2) * (3 * ((N : ℤ) + 5) ^ 2 - 2) * a (N + 2)
          + ((N : ℤ) + 5 - 2) * ((N : ℤ) + 5 - 3) * (3 * ((N : ℤ) + 5) - 4) * a (N + 1)
          - ((N : ℤ) + 5 - 4) * ((N : ℤ) + 5 - 3) ^ 2 * a N) = 0 := by
      linear_combination (((N : ℤ) + 2) ^ 2 - 2) * R2
        - (2 * ((N : ℤ) + 5) ^ 2 - 10 * ((N : ℤ) + 5) + 7) * R1 + (((N : ℤ) + 3) ^ 2 - 2) * R0
    rcases mul_eq_zero.mp h with h' | h'
    · rcases mul_eq_zero.mp h' with h'' | h''
      · exact absurd h'' q1
      · exact absurd h'' q2
    · linear_combination h'
  · intro n hn
    obtain ⟨N, rfl⟩ : ∃ N, n = N + 3 := ⟨n - 3, by omega⟩
    have t1 : N + 3 - 1 = N + 2 := by omega
    have t2 : N + 3 - 2 = N + 1 := by omega
    have t3 : N + 3 - 3 = N := by omega
    rw [t1, t2, t3]
    have R := OMA.P129833.rec3 N
    push_cast at R ⊢
    linear_combination R
