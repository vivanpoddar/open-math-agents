import OMAStatements.S_oeis_a355461
import Mathlib

open OMA.S_oeis_a355461

theorem OMA.solution : type_of% @OMA.S_oeis_a355461.main := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
