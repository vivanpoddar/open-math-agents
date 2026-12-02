import OMAStatements.S_oeis_a285388
import Mathlib

namespace OMA.H285388

lemma psum (N : ℕ) :
    Finset.sum (Finset.range N) (fun k => (Nat.cast (Nat.choose (2 * k) k) : ℚ) / (4 : ℚ) ^ k) =
      2 * N * (Nat.choose (2 * N) N : ℚ) / 4 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have h := Nat.succ_mul_centralBinom_succ N
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
    have hq : ((N + 1 : ℕ) : ℚ) * (Nat.choose (2 * (N + 1)) (N + 1) : ℚ) =
        2 * (2 * N + 1) * (Nat.choose (2 * N) N : ℚ) := by exact_mod_cast h
    have h4 : (4 : ℚ) ^ (N + 1) = 4 ^ N * 4 := pow_succ _ _
    rw [h4]
    have h4' : (0 : ℚ) < 4 ^ N := by positivity
    field_simp
    push_cast at hq ⊢
    linear_combination -2 * hq

end OMA.H285388

open OMA.S_oeis_a285388 in
theorem OMA.solution : type_of% @OMA.S_oeis_a285388.main := by
  intro n hn
  unfold sumA
  rw [OMA.H285388.psum]
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have h2 : (2 : ℚ) ^ (2 * n ^ 2 - 1) * 2 = 4 ^ (n ^ 2) := by
    rw [← pow_succ, show 2 * n ^ 2 - 1 + 1 = 2 * n ^ 2 by
      have : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
      omega, pow_mul]
    norm_num
  rw [← h2]
  push_cast
  field_simp
