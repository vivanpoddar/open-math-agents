import OMAStatements.S_oeis_a230059
import Mathlib

open OMA.S_oeis_a230059 PowerSeries

namespace OMA.P

lemma av2 (q : ℕ) : a (6 * q + 2) = 3 * (q : ℤ) ^ 2 + 1 * (q : ℤ) + 0 := by
  unfold a
  rw [if_neg (by omega)]
  push_cast
  rw [show ((6 * (q : ℤ) + 2 - 1) ^ 2 - 1) = 0 + 12 * (3 * (q : ℤ) ^ 2 + 1 * (q : ℤ) + 0) by ring,
    Int.add_mul_ediv_left _ _ (by norm_num : (12 : ℤ) ≠ 0)]
  norm_num
lemma av3 (q : ℕ) : a (6 * q + 3) = 3 * (q : ℤ) ^ 2 + 2 * (q : ℤ) + 0 := by
  unfold a
  rw [if_neg (by omega)]
  push_cast
  rw [show ((6 * (q : ℤ) + 3 - 1) ^ 2 - 1) = 3 + 12 * (3 * (q : ℤ) ^ 2 + 2 * (q : ℤ) + 0) by ring,
    Int.add_mul_ediv_left _ _ (by norm_num : (12 : ℤ) ≠ 0)]
  norm_num
lemma av4 (q : ℕ) : a (6 * q + 4) = 3 * (q : ℤ) ^ 2 + 3 * (q : ℤ) + 0 := by
  unfold a
  rw [if_neg (by omega)]
  push_cast
  rw [show ((6 * (q : ℤ) + 4 - 1) ^ 2 - 1) = 8 + 12 * (3 * (q : ℤ) ^ 2 + 3 * (q : ℤ) + 0) by ring,
    Int.add_mul_ediv_left _ _ (by norm_num : (12 : ℤ) ≠ 0)]
  norm_num
lemma av5 (q : ℕ) : a (6 * q + 5) = 3 * (q : ℤ) ^ 2 + 4 * (q : ℤ) + 1 := by
  unfold a
  rw [if_neg (by omega)]
  push_cast
  rw [show ((6 * (q : ℤ) + 5 - 1) ^ 2 - 1) = 3 + 12 * (3 * (q : ℤ) ^ 2 + 4 * (q : ℤ) + 1) by ring,
    Int.add_mul_ediv_left _ _ (by norm_num : (12 : ℤ) ≠ 0)]
  norm_num
lemma av6 (q : ℕ) : a (6 * q + 6) = 3 * (q : ℤ) ^ 2 + 5 * (q : ℤ) + 2 := by
  unfold a
  rw [if_neg (by omega)]
  push_cast
  rw [show ((6 * (q : ℤ) + 6 - 1) ^ 2 - 1) = 0 + 12 * (3 * (q : ℤ) ^ 2 + 5 * (q : ℤ) + 2) by ring,
    Int.add_mul_ediv_left _ _ (by norm_num : (12 : ℤ) ≠ 0)]
  norm_num
lemma av7 (q : ℕ) : a (6 * q + 7) = 3 * (q : ℤ) ^ 2 + 6 * (q : ℤ) + 2 := by
  unfold a
  rw [if_neg (by omega)]
  push_cast
  rw [show ((6 * (q : ℤ) + 7 - 1) ^ 2 - 1) = 11 + 12 * (3 * (q : ℤ) ^ 2 + 6 * (q : ℤ) + 2) by ring,
    Int.add_mul_ediv_left _ _ (by norm_num : (12 : ℤ) ≠ 0)]
  norm_num

set_option maxHeartbeats 1600000 in
lemma a_rec (m : ℕ) : a (m + 8) - a (m + 7) - a (m + 6) + a (m + 4) + a (m + 3) - a (m + 2) = 0 := by
  obtain ⟨q, hm⟩ : ∃ q, m = 6 * q + 0 ∨ m = 6 * q + 1 ∨ m = 6 * q + 2 ∨ m = 6 * q + 3 ∨
      m = 6 * q + 4 ∨ m = 6 * q + 5 := ⟨m / 6, by omega⟩
  rcases hm with hm | hm | hm | hm | hm | hm
  · subst hm
    have e0 : 6 * q + 0 + 8 = 6 * (q + 1) + 2 := by ring
    have e1 : 6 * q + 0 + 7 = 6 * q + 7 := by ring
    have e2 : 6 * q + 0 + 6 = 6 * q + 6 := by ring
    have e4 : 6 * q + 0 + 4 = 6 * q + 4 := by ring
    have e5 : 6 * q + 0 + 3 = 6 * q + 3 := by ring
    have e6 : 6 * q + 0 + 2 = 6 * q + 2 := by ring
    rw [e0, av2 (q + 1), e1, av7 q, e2, av6 q, e4, av4 q, e5, av3 q, e6, av2 q]
    push_cast
    ring
  · subst hm
    have e0 : 6 * q + 1 + 8 = 6 * (q + 1) + 3 := by ring
    have e1 : 6 * q + 1 + 7 = 6 * (q + 1) + 2 := by ring
    have e2 : 6 * q + 1 + 6 = 6 * q + 7 := by ring
    have e4 : 6 * q + 1 + 4 = 6 * q + 5 := by ring
    have e5 : 6 * q + 1 + 3 = 6 * q + 4 := by ring
    have e6 : 6 * q + 1 + 2 = 6 * q + 3 := by ring
    rw [e0, av3 (q + 1), e1, av2 (q + 1), e2, av7 q, e4, av5 q, e5, av4 q, e6, av3 q]
    push_cast
    ring
  · subst hm
    have e0 : 6 * q + 2 + 8 = 6 * (q + 1) + 4 := by ring
    have e1 : 6 * q + 2 + 7 = 6 * (q + 1) + 3 := by ring
    have e2 : 6 * q + 2 + 6 = 6 * (q + 1) + 2 := by ring
    have e4 : 6 * q + 2 + 4 = 6 * q + 6 := by ring
    have e5 : 6 * q + 2 + 3 = 6 * q + 5 := by ring
    have e6 : 6 * q + 2 + 2 = 6 * q + 4 := by ring
    rw [e0, av4 (q + 1), e1, av3 (q + 1), e2, av2 (q + 1), e4, av6 q, e5, av5 q, e6, av4 q]
    push_cast
    ring
  · subst hm
    have e0 : 6 * q + 3 + 8 = 6 * (q + 1) + 5 := by ring
    have e1 : 6 * q + 3 + 7 = 6 * (q + 1) + 4 := by ring
    have e2 : 6 * q + 3 + 6 = 6 * (q + 1) + 3 := by ring
    have e4 : 6 * q + 3 + 4 = 6 * q + 7 := by ring
    have e5 : 6 * q + 3 + 3 = 6 * q + 6 := by ring
    have e6 : 6 * q + 3 + 2 = 6 * q + 5 := by ring
    rw [e0, av5 (q + 1), e1, av4 (q + 1), e2, av3 (q + 1), e4, av7 q, e5, av6 q, e6, av5 q]
    push_cast
    ring
  · subst hm
    have e0 : 6 * q + 4 + 8 = 6 * (q + 1) + 6 := by ring
    have e1 : 6 * q + 4 + 7 = 6 * (q + 1) + 5 := by ring
    have e2 : 6 * q + 4 + 6 = 6 * (q + 1) + 4 := by ring
    have e4 : 6 * q + 4 + 4 = 6 * (q + 1) + 2 := by ring
    have e5 : 6 * q + 4 + 3 = 6 * q + 7 := by ring
    have e6 : 6 * q + 4 + 2 = 6 * q + 6 := by ring
    rw [e0, av6 (q + 1), e1, av5 (q + 1), e2, av4 (q + 1), e4, av2 (q + 1), e5, av7 q, e6, av6 q]
    push_cast
    ring
  · subst hm
    have e0 : 6 * q + 5 + 8 = 6 * (q + 1) + 7 := by ring
    have e1 : 6 * q + 5 + 7 = 6 * (q + 1) + 6 := by ring
    have e2 : 6 * q + 5 + 6 = 6 * (q + 1) + 5 := by ring
    have e4 : 6 * q + 5 + 4 = 6 * (q + 1) + 3 := by ring
    have e5 : 6 * q + 5 + 3 = 6 * (q + 1) + 2 := by ring
    have e6 : 6 * q + 5 + 2 = 6 * q + 7 := by ring
    rw [e0, av7 (q + 1), e1, av6 (q + 1), e2, av5 (q + 1), e4, av3 (q + 1), e5, av2 (q + 1), e6, av7 q]
    push_cast
    ring

set_option maxHeartbeats 1600000 in
lemma a_alc (n : ℕ) (hn : 5 ≤ n) :
    2 * a n = -2 * a (n - 3) - 4 * a (n - 2) - 4 * a (n - 1) + (n : ℤ) ^ 2 - 5 * n + 2 := by
  obtain ⟨q, hm⟩ : ∃ q, n = 6 * q + 0 + 5 ∨ n = 6 * q + 1 + 5 ∨ n = 6 * q + 2 + 5 ∨
      n = 6 * q + 3 + 5 ∨ n = 6 * q + 4 + 5 ∨ n = 6 * q + 5 + 5 := ⟨(n - 5) / 6, by omega⟩
  rcases hm with hm | hm | hm | hm | hm | hm
  · subst hm
    have f0 : 6 * q + 0 + 5 = 6 * q + 5 := by omega
    have f1 : 6 * q + 0 + 5 - 1 = 6 * q + 4 := by omega
    have f2 : 6 * q + 0 + 5 - 2 = 6 * q + 3 := by omega
    have f3 : 6 * q + 0 + 5 - 3 = 6 * q + 2 := by omega
    rw [f3, av2 q, f2, av3 q, f1, av4 q, f0, av5 q]
    push_cast
    ring
  · subst hm
    have f0 : 6 * q + 1 + 5 = 6 * q + 6 := by omega
    have f1 : 6 * q + 1 + 5 - 1 = 6 * q + 5 := by omega
    have f2 : 6 * q + 1 + 5 - 2 = 6 * q + 4 := by omega
    have f3 : 6 * q + 1 + 5 - 3 = 6 * q + 3 := by omega
    rw [f3, av3 q, f2, av4 q, f1, av5 q, f0, av6 q]
    push_cast
    ring
  · subst hm
    have f0 : 6 * q + 2 + 5 = 6 * q + 7 := by omega
    have f1 : 6 * q + 2 + 5 - 1 = 6 * q + 6 := by omega
    have f2 : 6 * q + 2 + 5 - 2 = 6 * q + 5 := by omega
    have f3 : 6 * q + 2 + 5 - 3 = 6 * q + 4 := by omega
    rw [f3, av4 q, f2, av5 q, f1, av6 q, f0, av7 q]
    push_cast
    ring
  · subst hm
    have f0 : 6 * q + 3 + 5 = 6 * (q + 1) + 2 := by omega
    have f1 : 6 * q + 3 + 5 - 1 = 6 * q + 7 := by omega
    have f2 : 6 * q + 3 + 5 - 2 = 6 * q + 6 := by omega
    have f3 : 6 * q + 3 + 5 - 3 = 6 * q + 5 := by omega
    rw [f3, av5 q, f2, av6 q, f1, av7 q, f0, av2 (q + 1)]
    push_cast
    ring
  · subst hm
    have f0 : 6 * q + 4 + 5 = 6 * (q + 1) + 3 := by omega
    have f1 : 6 * q + 4 + 5 - 1 = 6 * (q + 1) + 2 := by omega
    have f2 : 6 * q + 4 + 5 - 2 = 6 * q + 7 := by omega
    have f3 : 6 * q + 4 + 5 - 3 = 6 * q + 6 := by omega
    rw [f3, av6 q, f2, av7 q, f1, av2 (q + 1), f0, av3 (q + 1)]
    push_cast
    ring
  · subst hm
    have f0 : 6 * q + 5 + 5 = 6 * (q + 1) + 4 := by omega
    have f1 : 6 * q + 5 + 5 - 1 = 6 * (q + 1) + 3 := by omega
    have f2 : 6 * q + 5 + 5 - 2 = 6 * (q + 1) + 2 := by omega
    have f3 : 6 * q + 5 + 5 - 3 = 6 * q + 7 := by omega
    rw [f3, av7 q, f2, av2 (q + 1), f1, av3 (q + 1), f0, av4 (q + 1)]
    push_cast
    ring

lemma H1 (v : ℕ → ℤ) (d m : ℕ) (h : m < d) : coeff m (X ^ d * mk v) = 0 := by
  rw [coeff_X_pow_mul', if_neg (by omega)]

lemma H3 (v : ℕ → ℤ) (d m k : ℕ) (h : m = k + d) : coeff m (X ^ d * mk v) = v k := by
  subst h
  rw [coeff_X_pow_mul, coeff_mk]

end OMA.P

open OMA.P

set_option maxHeartbeats 3200000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a230059.main := by
  refine ⟨?_, a_alc⟩
  have e : mk a * ((1 - X) * (1 - X ^ 2) * (1 - X ^ 3) : PowerSeries ℤ)
      = mk a - X ^ 1 * mk a - X ^ 2 * mk a + X ^ 4 * mk a + X ^ 5 * mk a - X ^ 6 * mk a := by
    ring
  have e' : (X ^ 5 * (1 + X - X ^ 2) : PowerSeries ℤ) = X ^ 5 + X ^ 6 - X ^ 7 := by
    ring
  rw [e, e']
  have u0 : a 0 = 0 := by decide
  have u1 : a 1 = 0 := by decide
  have u2 : a 2 = 0 := by decide
  have u3 : a 3 = 0 := by decide
  have u4 : a 4 = 0 := by decide
  have u5 : a 5 = 1 := by decide
  have u6 : a 6 = 2 := by decide
  have u7 : a 7 = 2 := by decide
  ext n
  simp only [map_add, map_sub, coeff_mk, coeff_X_pow]
  rcases Nat.lt_or_ge n 8 with h | h
  · interval_cases n
    · rw [H1 _ 1 0 (by norm_num), H1 _ 2 0 (by norm_num), H1 _ 4 0 (by norm_num), H1 _ 5 0 (by norm_num), H1 _ 6 0 (by norm_num)]
      simp only [u0]
      norm_num
    · rw [H3 _ 1 1 0 rfl, H1 _ 2 1 (by norm_num), H1 _ 4 1 (by norm_num), H1 _ 5 1 (by norm_num), H1 _ 6 1 (by norm_num)]
      simp only [u0, u1]
      norm_num
    · rw [H3 _ 1 2 1 rfl, H3 _ 2 2 0 rfl, H1 _ 4 2 (by norm_num), H1 _ 5 2 (by norm_num), H1 _ 6 2 (by norm_num)]
      simp only [u0, u1, u2]
      norm_num
    · rw [H3 _ 1 3 2 rfl, H3 _ 2 3 1 rfl, H1 _ 4 3 (by norm_num), H1 _ 5 3 (by norm_num), H1 _ 6 3 (by norm_num)]
      simp only [u0, u1, u2, u3]
      norm_num
    · rw [H3 _ 1 4 3 rfl, H3 _ 2 4 2 rfl, H3 _ 4 4 0 rfl, H1 _ 5 4 (by norm_num), H1 _ 6 4 (by norm_num)]
      simp only [u0, u1, u2, u3, u4]
      norm_num
    · rw [H3 _ 1 5 4 rfl, H3 _ 2 5 3 rfl, H3 _ 4 5 1 rfl, H3 _ 5 5 0 rfl, H1 _ 6 5 (by norm_num)]
      simp only [u0, u1, u2, u3, u4, u5]
      norm_num
    · rw [H3 _ 1 6 5 rfl, H3 _ 2 6 4 rfl, H3 _ 4 6 2 rfl, H3 _ 5 6 1 rfl, H3 _ 6 6 0 rfl]
      simp only [u0, u1, u2, u3, u4, u5, u6]
      norm_num
    · rw [H3 _ 1 7 6 rfl, H3 _ 2 7 5 rfl, H3 _ 4 7 3 rfl, H3 _ 5 7 2 rfl, H3 _ 6 7 1 rfl]
      simp only [u0, u1, u2, u3, u4, u5, u6, u7]
      norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    have r := a_rec m
    rw [H3 _ 1 (m + 8) (m + 7) rfl, H3 _ 2 (m + 8) (m + 6) rfl, H3 _ 4 (m + 8) (m + 4) rfl, H3 _ 5 (m + 8) (m + 3) rfl, H3 _ 6 (m + 8) (m + 2) rfl]
    simp only [show ¬ (m + 8 = 5) from by omega, show ¬ (m + 8 = 6) from by omega, show ¬ (m + 8 = 7) from by omega, if_false]
    linarith
