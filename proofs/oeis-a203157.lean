import OMAStatements.S_oeis_a203157
import Mathlib

namespace OMA.P203157

open OMA.S_oeis_a203157

/-- The polynomial whose coefficients are the elementary symmetric functions of the first n terms. -/
noncomputable def Q (n : ℕ) : Polynomial ℤ :=
  (((Multiset.range n).map x).map (fun r => Polynomial.X + Polynomial.C r)).prod

noncomputable def b (n : ℕ) : ℤ := (Q n).coeff 1

noncomputable def p (n : ℕ) : ℤ := (Q n).coeff 0

lemma Q_succ (n : ℕ) : Q (n + 1) = (Polynomial.X + Polynomial.C (x n)) * Q n := by
  unfold Q
  rw [Multiset.range_succ, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons]

lemma b_zero : b 0 = 0 := by
  unfold b Q
  simp [Polynomial.coeff_one]

lemma p_zero : p 0 = 1 := by
  unfold p Q
  simp

lemma b_succ (n : ℕ) : b (n + 1) = p n + x n * b n := by
  unfold b p
  rw [Q_succ, add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]

lemma p_succ (n : ℕ) : p (n + 1) = x n * p n := by
  unfold p
  rw [Q_succ, add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_mul,
    zero_add]

lemma a_eq_b (n : ℕ) (hn : 1 ≤ n) : a n = b n := by
  unfold a b Q
  have h := Multiset.prod_X_add_C_coeff ((Multiset.range n).map x) (k := 1)
    (by rw [Multiset.card_map, Multiset.card_range]; exact hn)
  rw [Multiset.card_map, Multiset.card_range] at h
  exact h.symm

lemma two_x (n : ℕ) : 2 * x n = ((n : ℤ) + 1) * ((n : ℤ) + 2) := by
  unfold x
  have h : 2 * ((n + 1) * (n + 2) / 2) = (n + 1) * (n + 2) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self (n + 1)).two_dvd
  obtain ⟨t, ht⟩ : ∃ t, (n + 1) * (n + 2) / 2 = t := ⟨_, rfl⟩
  rw [ht] at h ⊢
  have h' : ((2 * t : ℕ) : ℤ) = (((n + 1) * (n + 2) : ℕ) : ℤ) := by
    rw [h]
  push_cast at h'
  linear_combination h'

lemma closed (n : ℕ) :
    (2 : ℤ) ^ n * p n = (n.factorial : ℤ) * ((n + 1).factorial : ℤ)
      ∧ (2 : ℤ) ^ n * b n = 2 * (n : ℤ) * (n.factorial : ℤ) * (n.factorial : ℤ) := by
  induction n with
  | zero =>
    rw [p_zero, b_zero]
    simp
  | succ n ih =>
    obtain ⟨hp, hb⟩ := ih
    have hx := two_x n
    have f1 : ((n + 1).factorial : ℤ) = ((n : ℤ) + 1) * (n.factorial : ℤ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have f2 : ((n + 1 + 1).factorial : ℤ) = ((n : ℤ) + 2) * ((n + 1).factorial : ℤ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    constructor
    · rw [p_succ, f2]
      have e : (2 : ℤ) ^ (n + 1) * (x n * p n) = (2 * x n) * ((2 : ℤ) ^ n * p n) := by ring
      rw [e, hx, hp, f1]
      ring
    · rw [b_succ, f1]
      have e : (2 : ℤ) ^ (n + 1) * (p n + x n * b n)
          = 2 * ((2 : ℤ) ^ n * p n) + (2 * x n) * ((2 : ℤ) ^ n * b n) := by ring
      rw [e, hx, hp, hb, f1]
      push_cast
      ring

end OMA.P203157

theorem OMA.solution : type_of% @OMA.S_oeis_a203157.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 from by omega, OMA.P203157.a_eq_b _ (by omega),
    OMA.P203157.a_eq_b _ (by omega)]
  have h2 := (OMA.P203157.closed (m + 2)).2
  have h1 := (OMA.P203157.closed (m + 1)).2
  have f : ((m + 2).factorial : ℤ) = ((m : ℤ) + 2) * ((m + 1).factorial : ℤ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hne : (2 : ℤ) ^ (m + 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  apply mul_left_cancel₀ hne
  rw [mul_zero]
  rw [f] at h2
  push_cast at h1 h2 ⊢
  have e : (2 : ℤ) ^ (m + 2) = 2 * (2 : ℤ) ^ (m + 1) := by ring
  linear_combination (2 * (-((m : ℤ) + 2) + 1)) * h2 + (2 * ((m : ℤ) + 2) ^ 3) * h1
