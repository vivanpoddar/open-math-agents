import OMAStatements.S_oeis_a077864
import Mathlib

open OMA.S_oeis_a077864 Polynomial

namespace OMA.P

lemma T_succ_two (m k : ℕ) : T (m + 1) (k + 2) = T m (k + 2) + T m (k + 1) + T m k := by
  unfold T
  rw [pow_succ, mul_add, mul_add, mul_one, coeff_add, coeff_add, coeff_mul_X, coeff_mul_X_pow]

lemma T_succ_one (m : ℕ) : T (m + 1) 1 = T m 1 + T m 0 := by
  unfold T
  have h1 : coeff ((1 + X + X ^ 2 : ℤ[X]) ^ m * X) 1 = coeff ((1 + X + X ^ 2 : ℤ[X]) ^ m) 0 :=
    coeff_mul_X _ 0
  have h2 : coeff ((1 + X + X ^ 2 : ℤ[X]) ^ m * X ^ 2) 1 = 0 := by
    rw [coeff_mul_X_pow']; simp
  rw [pow_succ, mul_add, mul_add, mul_one, coeff_add, coeff_add, h1, h2, add_zero]

lemma T_succ_zero (m : ℕ) : T (m + 1) 0 = T m 0 := by
  unfold T
  have h1 : coeff ((1 + X + X ^ 2 : ℤ[X]) ^ m * X) 0 = 0 := coeff_mul_X_zero _
  have h2 : coeff ((1 + X + X ^ 2 : ℤ[X]) ^ m * X ^ 2) 0 = 0 := by
    rw [coeff_mul_X_pow']; simp
  rw [pow_succ, mul_add, mul_add, mul_one, coeff_add, coeff_add, h1, h2, add_zero, add_zero]

lemma T_zero (k : ℕ) (hk : k ≠ 0) : T 0 k = 0 := by
  unfold T
  simp [coeff_one, hk]

lemma T_zero_zero : T 0 0 = 1 := by
  unfold T
  simp

lemma T_big (m k : ℕ) (h : 2 * m < k) : T m k = 0 := by
  unfold T
  apply coeff_eq_zero_of_natDegree_lt
  have h1 : (1 + X + X ^ 2 : ℤ[X]).natDegree ≤ 2 := by compute_degree
  calc ((1 + X + X ^ 2 : ℤ[X]) ^ m).natDegree
      ≤ m * (1 + X + X ^ 2 : ℤ[X]).natDegree := natDegree_pow_le
    _ ≤ m * 2 := Nat.mul_le_mul_left m h1
    _ < k := by omega

lemma T_odd (m j : ℕ) :
    T (m + 1) (2 * (j + 1) + 1) = T m (2 * (j + 1) + 1) + T m (2 * (j + 1)) + T m (2 * j + 1) := by
  have h := T_succ_two m (2 * j + 1)
  rw [show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by ring, show 2 * j + 1 + 1 = 2 * (j + 1) by ring] at h
  exact h

lemma T_even (m j : ℕ) :
    T (m + 1) (2 * (j + 1)) = T m (2 * (j + 1)) + T m (2 * j + 1) + T m (2 * j) := by
  have h := T_succ_two m (2 * j)
  rw [show 2 * j + 2 = 2 * (j + 1) by ring] at h
  exact h

noncomputable def S (N : ℕ) : ℤ := ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, T p.1 (2 * p.2 + 1)
noncomputable def E (N : ℕ) : ℤ := ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, T p.1 (2 * p.2)

lemma S_split (N : ℕ) :
    S (N + 1) = T (N + 1) 1 + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, T p.1 (2 * (p.2 + 1) + 1) := by
  unfold S
  exact Finset.Nat.sum_antidiagonal_succ' (f := fun p : ℕ × ℕ => T p.1 (2 * p.2 + 1))

lemma E_split (N : ℕ) :
    E (N + 1) = T (N + 1) 0 + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, T p.1 (2 * (p.2 + 1)) := by
  unfold E
  exact Finset.Nat.sum_antidiagonal_succ' (f := fun p : ℕ × ℕ => T p.1 (2 * p.2))

lemma S_rec (N : ℕ) : S (N + 2) = S (N + 1) + E (N + 1) + S N := by
  have h0 : S (N + 2) = T 0 (2 * (N + 2) + 1)
      + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (N + 1), T (p.1 + 1) (2 * p.2 + 1) := by
    unfold S
    exact Finset.Nat.sum_antidiagonal_succ (f := fun p : ℕ × ℕ => T p.1 (2 * p.2 + 1))
  have h1 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (N + 1), T (p.1 + 1) (2 * p.2 + 1)
      = T (N + 2) 1 + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, T (p.1 + 1) (2 * (p.2 + 1) + 1) :=
    Finset.Nat.sum_antidiagonal_succ' (f := fun p : ℕ × ℕ => T (p.1 + 1) (2 * p.2 + 1))
  have h2 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, T (p.1 + 1) (2 * (p.2 + 1) + 1)
      = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, T p.1 (2 * (p.2 + 1) + 1)
        + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, T p.1 (2 * (p.2 + 1))
        + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, T p.1 (2 * p.2 + 1) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun p _ => T_odd p.1 p.2)
  rw [h0, h1, h2, T_zero _ (by omega), T_succ_one, S_split, E_split]
  unfold S
  ring

lemma E_rec (N : ℕ) : E (N + 2) = E (N + 1) + S N + E N := by
  have h0 : E (N + 2) = T 0 (2 * (N + 2))
      + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (N + 1), T (p.1 + 1) (2 * p.2) := by
    unfold E
    exact Finset.Nat.sum_antidiagonal_succ (f := fun p : ℕ × ℕ => T p.1 (2 * p.2))
  have h1 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (N + 1), T (p.1 + 1) (2 * p.2)
      = T (N + 2) 0 + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, T (p.1 + 1) (2 * (p.2 + 1)) :=
    Finset.Nat.sum_antidiagonal_succ' (f := fun p : ℕ × ℕ => T (p.1 + 1) (2 * p.2))
  have h2 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, T (p.1 + 1) (2 * (p.2 + 1))
      = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, T p.1 (2 * (p.2 + 1))
        + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, T p.1 (2 * p.2 + 1)
        + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, T p.1 (2 * p.2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun p _ => T_even p.1 p.2)
  rw [h0, h1, h2, T_zero _ (by omega), T_succ_zero, E_split]
  unfold S E
  ring

lemma S_zero : S 0 = 0 := by
  unfold S
  simp [T_zero]

lemma E_zero : E 0 = 1 := by
  unfold E
  simp [T_zero_zero]

lemma S_one : S 1 = 1 := by
  rw [S_split 0, T_succ_one, T_zero 1 (by omega), T_zero_zero]
  simp [T_zero]

lemma E_one : E 1 = 1 := by
  rw [E_split 0, T_succ_zero, T_zero_zero]
  simp [T_zero]

lemma S_pure (M : ℕ) : S (M + 4) = 2 * S (M + 3) + S (M + 2) - S (M + 1) - S M := by
  have h1 : S (M + 4) = S (M + 3) + E (M + 3) + S (M + 2) := S_rec (M + 2)
  have h2 : E (M + 3) = E (M + 2) + S (M + 1) + E (M + 1) := E_rec (M + 1)
  have h3 : S (M + 3) = S (M + 2) + E (M + 2) + S (M + 1) := S_rec (M + 1)
  have h4 : S (M + 2) = S (M + 1) + E (M + 1) + S M := S_rec M
  linear_combination h1 + h2 - h3 - h4

lemma a_eq_S (n : ℕ) :
    a n = S (n + 1) ∧ a (n + 1) = S (n + 2) ∧ a (n + 2) = S (n + 3) ∧ a (n + 3) = S (n + 4) := by
  induction n with
  | zero =>
    have s2 : S 2 = 2 := by rw [S_rec 0, S_one, E_one, S_zero]; norm_num
    have e2 : E 2 = 2 := by rw [E_rec 0, E_one, S_zero, E_zero]; norm_num
    have s3 : S 3 = 5 := by rw [S_rec 1, s2, e2, S_one]; norm_num
    have e3 : E 3 = 4 := by rw [E_rec 1, e2, S_one, E_one]; norm_num
    have s4 : S 4 = 11 := by rw [S_rec 2, s3, e3, s2]; norm_num
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (1 : ℤ) = S 1; rw [S_one]
    · show (2 : ℤ) = S 2; rw [s2]
    · show (5 : ℤ) = S 3; rw [s3]
    · show (11 : ℤ) = S 4; rw [s4]
  | succ n ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    refine ⟨h1, h2, h3, ?_⟩
    have hp : S (n + 5) = 2 * S (n + 4) + S (n + 3) - S (n + 2) - S (n + 1) := S_pure (n + 1)
    show 2 * a (n + 3) + a (n + 2) - a (n + 1) - a n = S (n + 5)
    rw [hp, h0, h1, h2, h3]

lemma sum_eq (n : ℕ) :
    ∑ j ∈ Finset.range (n / 2 + 1), T (n + 1 - j) (2 * j + 1) = S (n + 1) := by
  unfold S
  rw [← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) ?_
  intro j hj hj'
  simp only [Finset.mem_range, not_lt] at hj hj'
  show T (n + 1 - j) (2 * j + 1) = 0
  exact T_big _ _ (by omega)

end OMA.P

open OMA.P in
theorem OMA.solution : type_of% @OMA.S_oeis_a077864.main := by
  intro n
  rw [sum_eq]
  exact (a_eq_S n).1
