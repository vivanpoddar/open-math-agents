import OMAStatements.S_oeis_a192416
import Mathlib

open OMA.S_oeis_a192416

namespace OMA.P

lemma sf2 : Squarefree (2 : ℕ) := Nat.prime_two.squarefree
lemma sf3 : Squarefree (3 : ℕ) := Nat.prime_three.squarefree
lemma sf5 : Squarefree (5 : ℕ) := Nat.prime_five.squarefree
lemma sf7 : Squarefree (7 : ℕ) := (by norm_num : Nat.Prime 7).squarefree
lemma sf6 : Squarefree (6 : ℕ) := by
  rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.squarefree_mul (by norm_num)]
  exact ⟨sf2, sf3⟩
lemma sf10 : Squarefree (10 : ℕ) := by
  rw [show (10 : ℕ) = 2 * 5 from rfl, Nat.squarefree_mul (by norm_num)]
  exact ⟨sf2, sf5⟩
lemma n4 : ¬ Squarefree (4 : ℕ) := fun h => by
  have := h 2 ⟨1, by norm_num⟩
  simp at this
lemma n8 : ¬ Squarefree (8 : ℕ) := fun h => by
  have := h 2 ⟨2, by norm_num⟩
  simp at this
lemma n9 : ¬ Squarefree (9 : ℕ) := fun h => by
  have := h 3 ⟨1, by norm_num⟩
  simp at this

lemma c6 : Nat.count Squarefree 6 = 4 := by
  show Nat.count Squarefree (0 + 1 + 1 + 1 + 1 + 1 + 1) = 4
  simp only [Nat.count_succ, Nat.count_zero]
  norm_num [sf2, sf3, n4, sf5]

lemma c7 : Nat.count Squarefree 7 = 5 := by
  show Nat.count Squarefree (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 5
  simp only [Nat.count_succ, Nat.count_zero]
  norm_num [sf2, sf3, n4, sf5, sf6]

lemma c10 : Nat.count Squarefree 10 = 6 := by
  show Nat.count Squarefree (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 6
  simp only [Nat.count_succ, Nat.count_zero]
  norm_num [sf2, sf3, n4, sf5, sf6, sf7, n8, n9]

lemma s4 : Nat.nth Squarefree 4 = 6 := by
  have h := Nat.nth_count (p := Squarefree) sf6
  rwa [c6] at h

lemma s5 : Nat.nth Squarefree 5 = 7 := by
  have h := Nat.nth_count (p := Squarefree) sf7
  rwa [c7] at h

lemma s6 : Nat.nth Squarefree 6 = 10 := by
  have h := Nat.nth_count (p := Squarefree) sf10
  rwa [c10] at h

end OMA.P

open OMA.P

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a192416.main) := by
  intro h
  have a5 : a 5 = 7 := by
    show Nat.nth Squarefree 5 - Nat.nth Squarefree 5 % (Nat.nth Squarefree 5 - Nat.nth Squarefree 4) = 7
    rw [s5, s4]
  have a6 : a 6 = 9 := by
    show Nat.nth Squarefree 6 - Nat.nth Squarefree 6 % (Nat.nth Squarefree 6 - Nat.nth Squarefree 5) = 9
    rw [s6, s5]
  have h6 : forming a 6 = a 6 := congrFun h 6
  have f6 : forming a 6 = a 6 - a 6 % (a 6 - a 5) := rfl
  rw [f6, a6, a5] at h6
  norm_num at h6
