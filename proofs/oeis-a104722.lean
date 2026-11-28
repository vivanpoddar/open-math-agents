import OMAStatements.S_oeis_a104722
import Mathlib

/-!
Proof of Mathar's recurrence for A104722 (self-convolution of the repeated Catalan numbers).

Splitting the convolution by the parity of the index and using the Catalan convolution gives
a(2m+1) = 2 Catalan(m+1) and a(2m+2) = Catalan(m+2) + Catalan(m+1). The stated recurrence then
follows, separately for even and odd n, from (n + 2) Catalan(n + 1) = (4 n + 2) Catalan(n).
-/

namespace OMA.P722

open Finset

lemma cat_rec (N : ℕ) :
    ((N : ℤ) + 2) * catalan (N + 1) = (4 * (N : ℤ) + 2) * catalan N := by
  have h1 := succ_mul_catalan_eq_centralBinom (N + 1)
  have h2 := succ_mul_catalan_eq_centralBinom N
  have h3 := Nat.succ_mul_centralBinom_succ N
  have hne : (N : ℤ) + 1 ≠ 0 := by positivity
  have h1' : ((N : ℤ) + 2) * catalan (N + 1) = (N + 1).centralBinom := by
    have : ((N + 1 + 1 : ℕ) : ℤ) * catalan (N + 1) = (N + 1).centralBinom := by
      exact_mod_cast h1
    push_cast at this
    linear_combination this
  have h2' : ((N : ℤ) + 1) * catalan N = N.centralBinom := by exact_mod_cast h2
  have h3' : ((N : ℤ) + 1) * (N + 1).centralBinom = 2 * (2 * N + 1) * N.centralBinom := by
    exact_mod_cast h3
  apply mul_left_cancel₀ hne
  linear_combination ((N : ℤ) + 1) * h1' + h3' - 2 * (2 * (N : ℤ) + 1) * h2'

lemma sum_pairs (f : ℕ → ℤ) (M : ℕ) :
    ∑ k ∈ range (2 * M), f k = ∑ i ∈ range M, (f (2 * i) + f (2 * i + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

lemma cat_conv (m : ℕ) :
    ∑ i ∈ range (m + 1), (catalan i : ℤ) * (catalan (m - i) : ℤ) = (catalan (m + 1) : ℤ) := by
  rw [catalan_succ]
  push_cast
  exact (Fin.sum_univ_eq_sum_range (fun i => (catalan i : ℤ) * (catalan (m - i) : ℤ)) (m + 1)).symm

lemma a_odd (m : ℕ) : OMA.S_oeis_a104722.a (2 * m + 1) = 2 * (catalan (m + 1) : ℤ) := by
  unfold OMA.S_oeis_a104722.a OMA.S_oeis_a104722.b
  rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring,
    sum_pairs (fun k => ((catalan (k / 2) : ℕ) : ℤ) * ((catalan ((2 * m + 1 - k) / 2) : ℕ) : ℤ))]
  have h : ∀ i ∈ range (m + 1),
      ((catalan (2 * i / 2) : ℕ) : ℤ) * ((catalan ((2 * m + 1 - 2 * i) / 2) : ℕ) : ℤ)
        + ((catalan ((2 * i + 1) / 2) : ℕ) : ℤ) * ((catalan ((2 * m + 1 - (2 * i + 1)) / 2) : ℕ) : ℤ)
      = 2 * ((catalan i : ℤ) * (catalan (m - i) : ℤ)) := by
    intro i hi
    have hi' : i < m + 1 := Finset.mem_range.mp hi
    have e1 : 2 * i / 2 = i := by omega
    have e2 : (2 * m + 1 - 2 * i) / 2 = m - i := by omega
    have e3 : (2 * i + 1) / 2 = i := by omega
    have e4 : (2 * m + 1 - (2 * i + 1)) / 2 = m - i := by omega
    rw [e1, e2, e3, e4]
    ring
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum, cat_conv]

lemma a_even (m : ℕ) :
    OMA.S_oeis_a104722.a (2 * m + 2) = (catalan (m + 2) : ℤ) + (catalan (m + 1) : ℤ) := by
  unfold OMA.S_oeis_a104722.a OMA.S_oeis_a104722.b
  rw [show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by ring, Finset.sum_range_succ,
    sum_pairs (fun k => ((catalan (k / 2) : ℕ) : ℤ) * ((catalan ((2 * m + 2 - k) / 2) : ℕ) : ℤ))]
  have h : ∀ i ∈ range (m + 1),
      ((catalan (2 * i / 2) : ℕ) : ℤ) * ((catalan ((2 * m + 2 - 2 * i) / 2) : ℕ) : ℤ)
        + ((catalan ((2 * i + 1) / 2) : ℕ) : ℤ) * ((catalan ((2 * m + 2 - (2 * i + 1)) / 2) : ℕ) : ℤ)
      = (catalan i : ℤ) * (catalan (m + 1 - i) : ℤ) + (catalan i : ℤ) * (catalan (m - i) : ℤ) := by
    intro i hi
    have hi' : i < m + 1 := Finset.mem_range.mp hi
    have e1 : 2 * i / 2 = i := by omega
    have e2 : (2 * m + 2 - 2 * i) / 2 = m + 1 - i := by omega
    have e3 : (2 * i + 1) / 2 = i := by omega
    have e4 : (2 * m + 2 - (2 * i + 1)) / 2 = m - i := by omega
    rw [e1, e2, e3, e4]
  have h1 := cat_conv (m + 1)
  rw [Finset.sum_range_succ] at h1
  have h2 := cat_conv m
  have e5 : 2 * (m + 1) / 2 = m + 1 := by omega
  have e6 : (2 * m + 2 - 2 * (m + 1)) / 2 = m + 1 - (m + 1) := by omega
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, e5, e6]
  linear_combination h1 + h2

end OMA.P722

theorem OMA.solution : type_of% @OMA.S_oeis_a104722.main := by
  intro n hn
  have R3 : ∀ m : ℕ, ((m : ℤ) + 4) * (catalan (m + 3) : ℤ) = (4 * (m : ℤ) + 10) * (catalan (m + 2) : ℤ) := by
    intro m
    have h := OMA.P722.cat_rec (m + 2)
    push_cast at h
    linear_combination h
  have R2 : ∀ m : ℕ, ((m : ℤ) + 3) * (catalan (m + 2) : ℤ) = (4 * (m : ℤ) + 6) * (catalan (m + 1) : ℤ) := by
    intro m
    have h := OMA.P722.cat_rec (m + 1)
    push_cast at h
    linear_combination h
  rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
  · obtain ⟨m, rfl⟩ : ∃ m, q = m + 2 := ⟨q - 2, by omega⟩
    have e0 : 2 * (m + 2) = 2 * (m + 1) + 2 := by ring
    have e1 : 2 * (m + 2) - 1 = 2 * (m + 1) + 1 := by omega
    have e2 : 2 * (m + 2) - 2 = 2 * m + 2 := by omega
    have e3 : 2 * (m + 2) - 3 = 2 * m + 1 := by omega
    rw [e1, e2, e3, e0, OMA.P722.a_even (m + 1), OMA.P722.a_odd (m + 1), OMA.P722.a_even m,
      OMA.P722.a_odd m]
    have h3 := R3 m
    have h2 := R2 m
    push_cast
    linear_combination 2 * h3 + 6 * h2
  · obtain ⟨m, rfl⟩ : ∃ m, q = m + 2 := ⟨q - 2, by omega⟩
    have e0 : 2 * (m + 2) + 1 = 2 * (m + 2) + 1 := rfl
    have e1 : 2 * (m + 2) + 1 - 1 = 2 * (m + 1) + 2 := by omega
    have e2 : 2 * (m + 2) + 1 - 2 = 2 * (m + 1) + 1 := by omega
    have e3 : 2 * (m + 2) + 1 - 3 = 2 * m + 2 := by omega
    rw [e1, e2, e3, OMA.P722.a_odd (m + 2), OMA.P722.a_even (m + 1), OMA.P722.a_odd (m + 1),
      OMA.P722.a_even m]
    have h3 := R3 m
    have h2 := R2 m
    push_cast
    linear_combination 6 * h3 + 2 * h2
