import OMAStatements.S_mo_356257
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_356257.main := by
  intro a b
  refine ⟨by simp [Matrix.det_fin_two_of], by simp [Matrix.det_fin_two_of], ?_⟩
  rw [Matrix.det_fin_two_of]
  constructor
  · intro h
    refine ⟨fun ha => h (by rw [ha]; ring), fun hb => h (by rw [hb]; ring)⟩
  · rintro ⟨ha, hb⟩ h
    have : a * b = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exact ha h'
    · exact hb h'
