import OMAStatements.S_mo_124111
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_124111.main := by
  intro n hn p hm hd
  have hc : p.coeff n = 1 := by rw [← hd]; exact hm.coeff_natDegree
  have hev : ∀ x : ℝ, p.eval x = ∑ i ∈ Finset.range (n + 1), p.coeff i * x ^ i := by
    intro x; rw [eval_eq_sum_range, hd]
  by_contra hcon
  push Not at hcon
  have key : ∀ x : ℝ, -1 ≤ x → x ≤ 1 → |p.eval x| < (1 / 2 : ℝ) ^ (n - 1) :=
    fun x h1 h2 => hcon x ⟨h1, h2⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl
  · have a := key 1 (by norm_num) (by norm_num)
    have b := key (-1) (by norm_num) (by norm_num)
    rw [hev] at a b
    simp [Finset.sum_range_succ, hc] at a b
    rw [abs_lt] at a b
    linarith [a.1, a.2, b.1, b.2]
  · have a := key 1 (by norm_num) (by norm_num)
    have b := key (-1) (by norm_num) (by norm_num)
    have c := key 0 (by norm_num) (by norm_num)
    rw [hev] at a b c
    simp [Finset.sum_range_succ, hc] at a b c
    rw [abs_lt] at a b c
    linarith [a.1, a.2, b.1, b.2, c.1, c.2]
  · have a := key 1 (by norm_num) (by norm_num)
    have b := key (-1) (by norm_num) (by norm_num)
    have c := key (1 / 2) (by norm_num) (by norm_num)
    have d := key (-1 / 2) (by norm_num) (by norm_num)
    rw [hev] at a b c d
    simp [Finset.sum_range_succ, hc] at a b c d
    rw [abs_lt] at a b c d
    norm_num at a b c d
    linarith [a.1, a.2, b.1, b.2, c.1, c.2, d.1, d.2]
