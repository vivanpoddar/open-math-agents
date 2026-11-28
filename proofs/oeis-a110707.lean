import OMAStatements.S_oeis_a110707
import Mathlib

open OMA.S_oeis_a110707 Finset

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

lemma choose_down (n j : ℕ) :
    ((n : ℚ) + 1) * (n.choose (j + 1) : ℚ) = ((n : ℚ) - j) * ((n + 1).choose (j + 1) : ℚ) := by
  rcases le_or_gt j n with h | h
  · have h1 := Nat.choose_mul_succ_eq n (j + 1)
    have h2 : ((n.choose (j + 1) * (n + 1) : ℕ) : ℚ)
        = (((n + 1).choose (j + 1) * (n + 1 - (j + 1)) : ℕ) : ℚ) := by rw [h1]
    rw [show n + 1 - (j + 1) = n - j by omega] at h2
    push_cast [Nat.cast_sub h] at h2
    linear_combination h2
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < j + 1),
      Nat.choose_eq_zero_of_lt (by omega : n + 1 < j + 1)]
    simp

lemma pascal (n j : ℕ) :
    ((n + 1).choose (j + 1) : ℚ) = (n.choose j : ℚ) + (n.choose (j + 1) : ℚ) := by
  rw [Nat.choose_succ_succ']
  push_cast
  ring

/-- numerator of the certificate -/
def Qp (n j : ℚ) : ℚ := 4 * j ^ 3 - 18 * j ^ 2 * n - 30 * j ^ 2 + 27 * j * n ^ 2 + 93 * j * n + 78 * j
  - 14 * n ^ 3 - 74 * n ^ 2 - 128 * n - 72

def H (n j : ℕ) : ℚ := Qp n ((j : ℚ) + 1) * ((n + 1).choose j : ℚ) ^ 3

lemma alg (n j X Y Z : ℚ) (hj : j + 1 ≠ 0) (hn : n + 1 ≠ 0)
    (r1 : (j + 1) * Y = (n + 1 - j) * X) (r2 : (n + 1) * Z = (n - j) * Y) :
    (n + 1) * ((n + 2) ^ 2 * (X + Y) ^ 3 - (7 * (n + 1) ^ 2 + 7 * (n + 1) + 2) * Y ^ 3
      - 8 * (n + 1) ^ 2 * Z ^ 3)
      = Qp n (j + 1 + 1) * Y ^ 3 - Qp n (j + 1) * X ^ 3 := by
  have eY : Y = (n + 1 - j) / (j + 1) * X := by
    field_simp
    linear_combination r1
  have eZ : Z = (n - j) / (n + 1) * Y := by
    field_simp
    linear_combination r2
  rw [eZ, eY]
  unfold Qp
  field_simp
  ring

lemma term (n j : ℕ) :
    ((n : ℚ) + 1) * (((n : ℚ) + 2) ^ 2 * ((n + 2).choose (j + 1) : ℚ) ^ 3
      - (7 * ((n : ℚ) + 1) ^ 2 + 7 * ((n : ℚ) + 1) + 2) * ((n + 1).choose (j + 1) : ℚ) ^ 3
      - 8 * ((n : ℚ) + 1) ^ 2 * (n.choose (j + 1) : ℚ) ^ 3) = H n (j + 1) - H n j := by
  have r1 := choose_rel (n + 1) j
  have r2 := choose_down n j
  rw [pascal (n + 1) j]
  unfold H
  push_cast at r1 ⊢
  exact alg n j _ _ _ (by positivity) (by positivity) r1 r2

lemma fr_ext (n K : ℕ) (h : n + 1 ≤ K) :
    (franel n : ℚ) = ∑ k ∈ range K, (n.choose k : ℚ) ^ 3 := by
  unfold franel
  push_cast
  apply sum_subset (range_subset_range.2 h)
  intro k hk hk'
  simp only [mem_range, not_lt] at hk hk'
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  simp

/-- Franel's recurrence -/
lemma franel_rec (n : ℕ) : ((n : ℚ) + 2) ^ 2 * (franel (n + 2) : ℚ)
    - (7 * ((n : ℚ) + 1) ^ 2 + 7 * ((n : ℚ) + 1) + 2) * (franel (n + 1) : ℚ)
    - 8 * ((n : ℚ) + 1) ^ 2 * (franel n : ℚ) = 0 := by
  have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ hn
  rw [fr_ext (n + 2) (n + 3) le_rfl, fr_ext (n + 1) (n + 3) (by omega), fr_ext n (n + 3) (by omega)]
  rw [mul_zero, mul_sub, mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_sum, mul_sum, mul_sum,
    ← sum_sub_distrib, ← sum_sub_distrib, sum_range_succ']
  have hs : ∑ k ∈ range (n + 2),
      (((n : ℚ) + 1) * ((n : ℚ) + 2) ^ 2 * ((n + 2).choose (k + 1) : ℚ) ^ 3
        - ((n : ℚ) + 1) * (7 * ((n : ℚ) + 1) ^ 2 + 7 * ((n : ℚ) + 1) + 2)
          * ((n + 1).choose (k + 1) : ℚ) ^ 3
        - ((n : ℚ) + 1) * (8 * ((n : ℚ) + 1) ^ 2) * (n.choose (k + 1) : ℚ) ^ 3)
      = H n (n + 2) - H n 0 := by
    rw [← sum_range_sub (fun k => H n k)]
    apply sum_congr rfl
    intro k _
    rw [← term n k]
    ring
  rw [hs]
  have h1 : H n (n + 2) = 0 := by
    unfold H
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  rw [h1]
  unfold H Qp
  simp only [Nat.choose_zero_right]
  push_cast
  ring

end OMA.P

open OMA.P in
theorem OMA.solution : type_of% @OMA.S_oeis_a110707.main := by
  intro n hn
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 4 := ⟨n - 4, by omega⟩
  have t1 : M + 4 - 1 = M + 3 := by omega
  have t2 : M + 4 - 2 = M + 2 := by omega
  have t3 : M + 4 - 3 = M + 1 := by omega
  rw [t1, t2, t3]
  unfold a
  have u1 : M + 4 - 1 = M + 3 := by omega
  have u2 : M + 3 - 1 = M + 2 := by omega
  have u3 : M + 2 - 1 = M + 1 := by omega
  have u4 : M + 1 - 1 = M := by omega
  rw [u1, u2, u3, u4]
  have f2 := franel_rec (M + 2)
  have f1 := franel_rec (M + 1)
  have f0 := franel_rec M
  have key : (((M + 4 : ℕ) : ℤ) ^ 2 * (2 * (franel (M + 3) : ℤ) + 2 * (franel (M + 4) : ℤ))
      - 3 * ((M + 4 : ℕ) : ℤ) * (2 * ((M + 4 : ℕ) : ℤ) - 1) * (2 * (franel (M + 2) : ℤ) + 2 * (franel (M + 3) : ℤ))
      - 3 * (((M + 4 : ℕ) : ℤ) - 1) * (5 * ((M + 4 : ℕ) : ℤ) - 12) * (2 * (franel (M + 1) : ℤ) + 2 * (franel (M + 2) : ℤ))
      - 8 * (((M + 4 : ℕ) : ℤ) - 3) ^ 2 * (2 * (franel M : ℤ) + 2 * (franel (M + 1) : ℤ)) : ℚ) = 0 := by
    push_cast at f2 f1 f0 ⊢
    linear_combination 2 * f2 + 4 * f1 + 2 * f0
  exact_mod_cast key
