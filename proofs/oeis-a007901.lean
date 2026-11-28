import OMAStatements.S_oeis_a007901
import Mathlib

open OMA.S_oeis_a007901

namespace OMA.P

lemma cat_rel (m : ℕ) :
    ((m : ℤ) + 2) * (catalan (m + 1) : ℤ) = 2 * (2 * (m : ℤ) + 1) * (catalan m : ℤ) := by
  have h1 : ((m : ℤ) + 1 + 1) * (catalan (m + 1) : ℤ) = ((m + 1).centralBinom : ℤ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom (m + 1)
  have h2 : ((m : ℤ) + 1) * (catalan m : ℤ) = (m.centralBinom : ℤ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom m
  have h3 : ((m : ℤ) + 1) * ((m + 1).centralBinom : ℤ) = 2 * (2 * (m : ℤ) + 1) * (m.centralBinom : ℤ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ m
  have hm : ((m : ℤ) + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ hm
  linear_combination ((m : ℤ) + 1) * h1 + h3 - 2 * (2 * (m : ℤ) + 1) * h2

lemma s_succ (m : ℕ) : s (m + 1) = -2 * (catalan m : ℤ) := by
  unfold s
  simp

lemma e_big (m : ℕ) : e (m + 4)
    = -2 * (catalan (m + 3) : ℤ) + 6 * (catalan (m + 2) : ℤ) - 2 * (catalan (m + 1) : ℤ) := by
  have c1 : 1 ≤ m + 4 := by omega
  have c2 : 2 ≤ m + 4 := by omega
  have n0 : ¬ (m + 4 = 0) := by omega
  have n1 : ¬ (m + 4 = 1) := by omega
  have n2 : ¬ (m + 4 = 2) := by omega
  have n3 : ¬ (m + 4 = 3) := by omega
  unfold e
  simp only [if_pos c1, if_pos c2, if_neg n0, if_neg n1, if_neg n2, if_neg n3]
  rw [show m + 4 - 1 = (m + 2) + 1 by omega, show m + 4 - 2 = (m + 1) + 1 by omega,
    show m + 4 = (m + 3) + 1 from rfl, s_succ, s_succ, s_succ]
  ring

end OMA.P

open OMA.P in
theorem OMA.solution : type_of% @OMA.S_oeis_a007901.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 8 := ⟨n - 8, by omega⟩
  have t1 : N + 8 - 1 = N + 7 := by omega
  have t2 : N + 8 - 2 = N + 6 := by omega
  have t3 : N + 8 - 3 = N + 5 := by omega
  have t4 : N + 8 - 4 = N + 4 := by omega
  rw [t1, t2, t3, t4]
  have h8 : a (N + 8) = e (N + 5) + 7 * a (N + 7) - 14 * a (N + 6) + 9 * a (N + 5) := rfl
  have h7 : a (N + 7) = e (N + 4) + 7 * a (N + 6) - 14 * a (N + 5) + 9 * a (N + 4) := rfl
  have e5 := e_big (N + 1)
  have e4 := e_big N
  have r1 := cat_rel (N + 1)
  have r2 := cat_rel (N + 2)
  have r3 := cat_rel (N + 3)
  have key : ((N : ℤ) + 5) * N * e (N + 5) - 2 * ((N : ℤ) + 2) * (2 * N + 3) * e (N + 4) = 0 := by
    have hm : (((N : ℤ) + 3) * ((N : ℤ) + 4)) ≠ 0 := by positivity
    apply mul_left_cancel₀ hm
    rw [show N + 5 = N + 1 + 4 from rfl, e5, e4]
    push_cast at r1 r2 r3 ⊢
    linear_combination (-2 * (N : ℤ) ^ 3 - 14 * (N : ℤ) ^ 2 - 24 * (N : ℤ)) * r3
      + (6 * (N : ℤ) ^ 3 + 48 * (N : ℤ) ^ 2 + 114 * (N : ℤ) + 72) * r2
      + (-2 * (N : ℤ) ^ 3 - 18 * (N : ℤ) ^ 2 - 52 * (N : ℤ) - 48) * r1
  rw [h8, h7]
  push_cast
  linear_combination key
