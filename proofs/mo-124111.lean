import OMAStatements.S_mo_124111
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_124111.main := by
  intro n hn p hm hd
  have hev : ∀ x : ℝ, p.eval x = ∑ i ∈ Finset.range (n + 1), p.coeff i * x ^ i := by
    intro x; rw [eval_eq_sum_range, hd]
  have hlead : p.coeff n = 1 := by
    have := hm.coeff_natDegree
    rwa [hd] at this
  by_contra H
  push_neg at H
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  have m1 := H 1 (by norm_num)
  have m2 := H (-1) (by norm_num)
  rw [hev] at m1 m2
  rcases hn with rfl | rfl | rfl
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, hlead] at m1 m2
    norm_num at m1 m2
    rw [abs_lt] at m1 m2
    obtain ⟨a1, b1⟩ := m1
    obtain ⟨a2, b2⟩ := m2
    linarith
  · have m0 := H 0 (by norm_num)
    rw [hev] at m0
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hlead] at m0 m1 m2
    norm_num at m0 m1 m2
    rw [abs_lt] at m0 m1 m2
    obtain ⟨a0, b0⟩ := m0
    obtain ⟨a1, b1⟩ := m1
    obtain ⟨a2, b2⟩ := m2
    linarith
  · have m3 := H (1 / 2) (by norm_num)
    have m4 := H (-1 / 2) (by norm_num)
    rw [hev] at m3 m4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hlead] at m1 m2 m3 m4
    norm_num at m1 m2 m3 m4
    rw [abs_lt] at m1 m2 m3 m4
    obtain ⟨a1, b1⟩ := m1
    obtain ⟨a2, b2⟩ := m2
    obtain ⟨a3, b3⟩ := m3
    obtain ⟨a4, b4⟩ := m4
    linarith
