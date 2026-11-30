import OMAStatements.S_mo_390251
import Mathlib

open Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390251.main) := by
  intro h
  have hred : OMA.S_mo_390251.ReduciblePoly ((X : ℚ[X]) ^ 2 - 1) := by
    refine ⟨X - 1, X + 1, ?_, ?_, by ring⟩
    · intro hu
      have := Polynomial.degree_eq_zero_of_isUnit hu
      rw [show (X : ℚ[X]) - 1 = X - C 1 by simp, degree_X_sub_C] at this
      exact absurd this (by decide)
    · intro hu
      have := Polynomial.degree_eq_zero_of_isUnit hu
      rw [show (X : ℚ[X]) + 1 = X - C (-1) by simp, degree_X_sub_C] at this
      exact absurd this (by decide)
  have hirr := h _ hred
  rw [sub_add_cancel] at hirr
  rcases hirr.isUnit_or_isUnit (pow_two (X : ℚ[X])) with hu | hu <;> exact Polynomial.not_isUnit_X hu
