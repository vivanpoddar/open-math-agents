import OMAStatements.S_oeis_a193659
import Mathlib

open OMA.S_oeis_a193659 Finset

namespace OMA.P

/-- r as an integer sequence -/
def rz (k : ℕ) : ℤ := (r k : ℤ)

lemma r_succ (k : ℕ) : r (k + 1) = ∑ i ∈ range (k + 1), (k + i + 1) * r (k - i) := by
  rw [r, Fin.sum_univ_eq_sum_range (fun i => (k + i + 1) * r (k - i)) (k + 1)]

lemma r_form (k : ℕ) : rz (k + 1) = ∑ j ∈ range (k + 1), (2 * (k : ℤ) - j + 1) * rz j := by
  unfold rz
  rw [r_succ, ← Finset.sum_range_reflect (fun j => (2 * (k : ℤ) - j + 1) * (r j : ℤ)) (k + 1)]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  push_cast [Nat.cast_sub (by omega : i ≤ k)]
  ring

lemma r_step (k : ℕ) : rz (k + 2) = ((k : ℤ) + 3) * rz (k + 1) + 2 * ∑ j ∈ range (k + 1), rz j := by
  have h1 := r_form (k + 1)
  rw [Finset.sum_range_succ] at h1
  have h2 := r_form k
  have e : ∑ j ∈ range (k + 1), (2 * ((k + 1 : ℕ) : ℤ) - j + 1) * rz j
      = ∑ j ∈ range (k + 1), (2 * (k : ℤ) - j + 1) * rz j + 2 * ∑ j ∈ range (k + 1), rz j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [e, ← h2] at h1
  rw [h1]
  push_cast
  ring

lemma r_rec (k : ℕ) : rz (k + 3) = ((k : ℤ) + 5) * rz (k + 2) - ((k : ℤ) + 1) * rz (k + 1) := by
  have h1 := r_step (k + 1)
  have h2 := r_step k
  rw [Finset.sum_range_succ] at h1
  push_cast at h1
  linarith

/-- the binomial transform -/
def B (f : ℕ → ℤ) (n : ℕ) : ℤ := ∑ k ∈ range (n + 1), (n.choose k : ℤ) * f k

lemma a_eq (n : ℕ) : (a n : ℤ) = B rz n := by
  unfold a B rz
  rw [← Finset.sum_range_reflect (fun k => (n.choose k : ℤ) * (r k : ℤ)) (n + 1)]
  push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [Nat.choose_symm (by omega : k ≤ n)]

lemma T1 (f : ℕ → ℤ) (n : ℕ) : B (fun k => f (k + 1)) n = B f (n + 1) - B f n := by
  unfold B
  rw [Finset.sum_range_succ' (fun k => ((n + 1).choose k : ℤ) * f k) (n + 1),
    Finset.sum_range_succ' (fun k => (n.choose k : ℤ) * f k) n]
  have e : ∑ k ∈ range (n + 1), ((n + 1).choose (k + 1) : ℤ) * f (k + 1)
      = ∑ k ∈ range (n + 1), (n.choose k : ℤ) * f (k + 1)
        + ∑ k ∈ range (n + 1), (n.choose (k + 1) : ℤ) * f (k + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.choose_succ_succ]
    push_cast
    ring
  rw [e, Finset.sum_range_succ (fun k => (n.choose (k + 1) : ℤ) * f (k + 1)) n,
    Nat.choose_succ_self]
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, zero_mul, add_zero]
  ring

lemma T2 (f : ℕ → ℤ) (n : ℕ) :
    B (fun k => (k : ℤ) * f k) (n + 1) = ((n : ℤ) + 1) * B (fun k => f (k + 1)) n := by
  unfold B
  rw [Finset.sum_range_succ' (fun k => ((n + 1).choose k : ℤ) * ((k : ℤ) * f k)) (n + 1),
    Finset.mul_sum]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := Nat.add_one_mul_choose_eq n k
  have h' : ((n : ℤ) + 1) * (n.choose k : ℤ) = ((n + 1).choose (k + 1) : ℤ) * ((k : ℤ) + 1) := by
    exact_mod_cast h
  push_cast
  linear_combination (-(f (k + 1))) * h'

lemma key (n : ℕ) : (a (n + 4) : ℤ) - ((n : ℤ) + 9) * a (n + 3) + (4 * (n : ℤ) + 18) * a (n + 2)
    - (5 * (n : ℤ) + 12) * a (n + 1) + 2 * ((n : ℤ) + 1) * a n = 0 := by
  have z : B (fun k => rz (k + 3) - ((k : ℤ) + 5) * rz (k + 2) + ((k : ℤ) + 1) * rz (k + 1)) (n + 1) = 0 := by
    unfold B
    refine Finset.sum_eq_zero fun k _ => ?_
    beta_reduce
    rw [r_rec k]
    ring
  have split : B (fun k => rz (k + 3) - ((k : ℤ) + 5) * rz (k + 2) + ((k : ℤ) + 1) * rz (k + 1)) (n + 1)
      = B (fun k => rz (k + 3)) (n + 1) - B (fun k => (k : ℤ) * rz (k + 2)) (n + 1)
        - 5 * B (fun k => rz (k + 2)) (n + 1) + B (fun k => (k : ℤ) * rz (k + 1)) (n + 1)
        + B (fun k => rz (k + 1)) (n + 1) := by
    unfold B
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have s1 : ∀ m, B (fun k => rz (k + 1)) m = (a (m + 1) : ℤ) - a m := by
    intro m
    rw [T1 rz m, a_eq, a_eq]
  have s2 : ∀ m, B (fun k => rz (k + 2)) m = (a (m + 2) : ℤ) - 2 * a (m + 1) + a m := by
    intro m
    have h := T1 (fun k => rz (k + 1)) m
    rw [s1, s1] at h
    rw [h]
    ring
  have s3 : ∀ m, B (fun k => rz (k + 3)) m
      = (a (m + 3) : ℤ) - 3 * a (m + 2) + 3 * a (m + 1) - a m := by
    intro m
    have h := T1 (fun k => rz (k + 2)) m
    rw [s2, s2] at h
    rw [h]
    ring
  have t2 := T2 (fun k => rz (k + 2)) n
  have t1 := T2 (fun k => rz (k + 1)) n
  rw [s3] at t2
  rw [s2] at t1
  rw [split, s3, s2, s1, t2, t1] at z
  linear_combination z

end OMA.P

theorem OMA.solution : type_of% @OMA.S_oeis_a193659.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have h := OMA.P.key m
  have t1 : m + 4 - 1 = m + 3 := by omega
  have t2 : m + 4 - 2 = m + 2 := by omega
  have t3 : m + 4 - 3 = m + 1 := by omega
  have t4 : m + 4 - 4 = m := by omega
  rw [t1, t2, t3, t4]
  push_cast
  linear_combination h
