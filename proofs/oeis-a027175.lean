import OMAStatements.S_oeis_a027175
import Mathlib

open OMA.S_oeis_a027175

namespace OMA.P027175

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

/-- central binomial coefficient C(2m+2, m+1) -/
def cb (m : ℕ) : ℚ := ((2 * m + 2).choose (m + 1) : ℚ)

lemma cb_succ (m : ℕ) : ((m : ℚ) + 2) * cb (m + 1) = 2 * (2 * (m : ℚ) + 3) * cb m := by
  have h := Nat.succ_mul_centralBinom_succ (m + 1)
  have h2 : (((m + 1 + 1) * (m + 1 + 1).centralBinom : ℕ) : ℚ)
      = ((2 * (2 * (m + 1) + 1) * (m + 1).centralBinom : ℕ) : ℚ) := by
    rw [h]
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h2
  unfold cb
  rw [show 2 * (m + 1) + 2 = 2 * (m + 1 + 1) by ring, show 2 * m + 2 = 2 * (m + 1) by ring]
  push_cast at h2 ⊢
  linear_combination h2

/-- a(m+1) + 4 = t(2m+1, m), in terms of the central binomial coefficient -/
lemma tv (m : ℕ) : 2 * ((m : ℚ) + 2) * (t (2 * m + 1) m : ℚ) = (9 * (m : ℚ) + 14) * cb m := by
  have A1 := cdown (2 * m + 2) (m + 1)
  have A2 := choose_rel (2 * m + 2) m
  have A3 := cup (2 * m + 1) m
  unfold t cb
  rw [show 2 * m + 1 + 2 = 2 * m + 2 + 1 by ring, show 2 * m + 1 + 1 = 2 * m + 2 by ring]
  rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring] at A3
  push_cast at A1 A2 A3 ⊢
  have hm : ((m : ℚ) + 1) ≠ 0 := by positivity
  have A3' : 2 * ((2 * m + 1).choose m : ℚ) = ((2 * m + 2).choose (m + 1) : ℚ) := by
    have h : ((m : ℚ) + 1) * (2 * ((2 * m + 1).choose m : ℚ) - ((2 * m + 2).choose (m + 1) : ℚ)) = 0 := by
      linear_combination -A3
    have h' := (mul_eq_zero.mp h).resolve_left hm
    linear_combination h'
  linear_combination 2 * A1 - 2 * A2 + ((m : ℚ) + 2) * A3'

lemma av (m : ℕ) : (a (m + 1) : ℚ) = (t (2 * m + 1) m : ℚ) - 4 := by
  unfold a T
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, Nat.add_sub_cancel]
  have h0 : t 0 0 = 5 := by decide
  rw [h0]
  push_cast
  ring

end OMA.P027175

theorem OMA.solution : type_of% @OMA.S_oeis_a027175.main := by
  intro n hn
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 3 := ⟨n - 3, by omega⟩
  have t1 : M + 3 - 1 = M + 2 := by omega
  have t2 : M + 3 - 2 = M + 1 := by omega
  rw [t1, t2]
  have e3 := OMA.P027175.av (M + 2)
  have e2 := OMA.P027175.av (M + 1)
  have e1 := OMA.P027175.av M
  have v3 := OMA.P027175.tv (M + 2)
  have v2 := OMA.P027175.tv (M + 1)
  have v1 := OMA.P027175.tv M
  have c2 := OMA.P027175.cb_succ (M + 1)
  have c1 := OMA.P027175.cb_succ M
  push_cast at v3 v2 v1 c2 c1
  have h4 : ((M : ℚ) + 4) ≠ 0 := by positivity
  have h3 : ((M : ℚ) + 3) ≠ 0 := by positivity
  have h2 : ((M : ℚ) + 2) ≠ 0 := by positivity
  have key : 2 * (((M : ℚ) + 3) + 1) * (a (M + 3) : ℚ) + (-7 * ((M : ℚ) + 3) - 5) * (a (M + 2) : ℚ)
      + 2 * (-2 * ((M : ℚ) + 3) + 3) * (a (M + 1) : ℚ) + 12 * (-3 * ((M : ℚ) + 3) + 1) = 0 := by
    rw [e3, e2, e1]
    have w3 : (t (2 * (M + 2) + 1) (M + 2) : ℚ)
        = (9 * ((M : ℚ) + 2) + 14) * OMA.P027175.cb (M + 2) / (2 * ((M : ℚ) + 4)) := by
      field_simp
      linear_combination v3
    have w2 : (t (2 * (M + 1) + 1) (M + 1) : ℚ)
        = (9 * ((M : ℚ) + 1) + 14) * OMA.P027175.cb (M + 1) / (2 * ((M : ℚ) + 3)) := by
      field_simp
      linear_combination v2
    have w1 : (t (2 * M + 1) M : ℚ) = (9 * (M : ℚ) + 14) * OMA.P027175.cb M / (2 * ((M : ℚ) + 2)) := by
      field_simp
      linear_combination v1
    have k2 : OMA.P027175.cb (M + 2)
        = 2 * (2 * ((M : ℚ) + 1) + 3) * OMA.P027175.cb (M + 1) / ((M : ℚ) + 3) := by
      field_simp
      linear_combination c2
    have k1 : OMA.P027175.cb (M + 1) = 2 * (2 * (M : ℚ) + 3) * OMA.P027175.cb M / ((M : ℚ) + 2) := by
      field_simp
      linear_combination c1
    rw [w3, w2, w1, k2, k1]
    field_simp
    ring
  exact_mod_cast key
