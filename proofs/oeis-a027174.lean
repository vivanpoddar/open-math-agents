import OMAStatements.S_oeis_a027174
import Mathlib

open OMA.S_oeis_a027174

namespace OMA.P027174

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

/-- central binomial coefficient C(2m+4, m+2) -/
def cb (m : ℕ) : ℚ := ((2 * m + 4).choose (m + 2) : ℚ)

lemma cb_succ (m : ℕ) : ((m : ℚ) + 3) * cb (m + 1) = 2 * (2 * (m : ℚ) + 5) * cb m := by
  have h := Nat.succ_mul_centralBinom_succ (m + 2)
  have h2 : (((m + 2 + 1) * (m + 2 + 1).centralBinom : ℕ) : ℚ)
      = ((2 * (2 * (m + 2) + 1) * (m + 2).centralBinom : ℕ) : ℚ) := by
    rw [h]
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h2
  unfold cb
  rw [show 2 * (m + 1) + 4 = 2 * (m + 2 + 1) by ring, show m + 1 + 2 = m + 2 + 1 by ring,
    show 2 * m + 4 = 2 * (m + 2) by ring]
  push_cast at h2 ⊢
  linear_combination h2

/-- t(2m+4, m) in terms of the central binomial coefficient -/
lemma tv (m : ℕ) : (t (2 * m + 4) m : ℚ) * (((m : ℚ) + 3) * ((m : ℚ) + 4) * ((m : ℚ) + 5))
    = cb m * (((m : ℚ) + 2) * (9 * (m : ℚ) ^ 2 + 50 * (m : ℚ) + 65)) := by
  have B1 := choose_rel (2 * m + 4) (m + 1)
  have B2 := choose_rel (2 * m + 4) m
  have B3 := cdown (2 * m + 4) (m + 1)
  have B4 := cdown (2 * m + 4) m
  have B5 := cdown (2 * m + 4 + 1) (m + 1)
  unfold t cb
  rw [show 2 * m + 4 + 2 = 2 * m + 4 + 1 + 1 by ring]
  rw [show m + 1 + 1 = m + 2 by ring] at B1
  push_cast at B1 B2 B3 B4 B5 ⊢
  have h3 : ((m : ℚ) + 3) ≠ 0 := by positivity
  have h4 : ((m : ℚ) + 4) ≠ 0 := by positivity
  have h5 : ((m : ℚ) + 5) ≠ 0 := by positivity
  have e1 : ((2 * m + 4).choose (m + 1) : ℚ) = ((m : ℚ) + 2) * ((2 * m + 4).choose (m + 2) : ℚ) / ((m : ℚ) + 3) := by
    field_simp
    linear_combination -B1
  have e0 : ((2 * m + 4).choose m : ℚ) = ((m : ℚ) + 1) * ((2 * m + 4).choose (m + 1) : ℚ) / ((m : ℚ) + 4) := by
    field_simp
    linear_combination -B2
  have e3 : ((2 * m + 4 + 1).choose (m + 1) : ℚ)
      = (2 * (m : ℚ) + 5) * ((2 * m + 4).choose (m + 1) : ℚ) / ((m : ℚ) + 4) := by
    field_simp
    linear_combination B3
  have e4 : ((2 * m + 4 + 1).choose m : ℚ) = (2 * (m : ℚ) + 5) * ((2 * m + 4).choose m : ℚ) / ((m : ℚ) + 5) := by
    field_simp
    linear_combination B4
  have e5 : ((2 * m + 4 + 1 + 1).choose (m + 1) : ℚ)
      = (2 * (m : ℚ) + 6) * ((2 * m + 4 + 1).choose (m + 1) : ℚ) / ((m : ℚ) + 5) := by
    field_simp
    linear_combination B5
  rw [e5, e4, e3, e0, e1]
  field_simp
  ring

lemma av (m : ℕ) : (a (m + 2) : ℚ) = (t (2 * m + 4) m : ℚ) - 4 := by
  unfold a T
  rw [show 2 * (m + 2) = 2 * m + 4 by ring, Nat.add_sub_cancel]
  have h0 : t 0 0 = 5 := by decide
  rw [h0]
  push_cast
  ring

end OMA.P027174

set_option maxRecDepth 20000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a027174.main := by
  intro n hn
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 4 := ⟨n - 4, by omega⟩
  have t1 : M + 4 - 1 = M + 3 := by omega
  have t2 : M + 4 - 2 = M + 2 := by omega
  rw [t1, t2]
  have e3 := OMA.P027174.av (M + 2)
  have e2 := OMA.P027174.av (M + 1)
  have e1 := OMA.P027174.av M
  have v3 := OMA.P027174.tv (M + 2)
  have v2 := OMA.P027174.tv (M + 1)
  have v1 := OMA.P027174.tv M
  have c2 := OMA.P027174.cb_succ (M + 1)
  have c1 := OMA.P027174.cb_succ M
  push_cast at v3 v2 v1 c2 c1
  have key : -2 * (((M : ℚ) + 4) + 3) * (139 * ((M : ℚ) + 4) - 175) * (a (M + 4) : ℚ)
      + (1279 * ((M : ℚ) + 4) ^ 2 + 1334 * ((M : ℚ) + 4) - 1089) * (a (M + 3) : ℚ)
      - 2 * (167 * ((M : ℚ) + 4) + 121) * (2 * ((M : ℚ) + 4) - 3) * (a (M + 2) : ℚ)
      + 12 * (111 * ((M : ℚ) + 4) ^ 2 + 456 * ((M : ℚ) + 4) + 229) = 0 := by
    rw [e3, e2, e1]
    have w3 : (t (2 * (M + 2) + 4) (M + 2) : ℚ)
        = OMA.P027174.cb (M + 2) * ((((M : ℚ) + 2) + 2) * (9 * ((M : ℚ) + 2) ^ 2 + 50 * ((M : ℚ) + 2) + 65))
          / ((((M : ℚ) + 2) + 3) * (((M : ℚ) + 2) + 4) * (((M : ℚ) + 2) + 5)) := by
      field_simp
      linear_combination v3
    have w2 : (t (2 * (M + 1) + 4) (M + 1) : ℚ)
        = OMA.P027174.cb (M + 1) * ((((M : ℚ) + 1) + 2) * (9 * ((M : ℚ) + 1) ^ 2 + 50 * ((M : ℚ) + 1) + 65))
          / ((((M : ℚ) + 1) + 3) * (((M : ℚ) + 1) + 4) * (((M : ℚ) + 1) + 5)) := by
      field_simp
      linear_combination v2
    have w1 : (t (2 * M + 4) M : ℚ)
        = OMA.P027174.cb M * (((M : ℚ) + 2) * (9 * (M : ℚ) ^ 2 + 50 * (M : ℚ) + 65))
          / (((M : ℚ) + 3) * ((M : ℚ) + 4) * ((M : ℚ) + 5)) := by
      field_simp
      linear_combination v1
    have k2 : OMA.P027174.cb (M + 2)
        = 2 * (2 * ((M : ℚ) + 1) + 5) * OMA.P027174.cb (M + 1) / (((M : ℚ) + 1) + 3) := by
      field_simp
      linear_combination c2
    have k1 : OMA.P027174.cb (M + 1) = 2 * (2 * (M : ℚ) + 5) * OMA.P027174.cb M / ((M : ℚ) + 3) := by
      field_simp
      linear_combination c1
    rw [w3, w2, w1, k2, k1]
    field_simp
    ring
  exact_mod_cast key
