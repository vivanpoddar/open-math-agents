import OMAStatements.S_mo_380707
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_380707.main := by
  intro α β hα hirr h
  have hb : β < 0 := by
    by_contra hcon
    push_neg at hcon
    have : 0 ≤ 1 / β := by positivity
    linarith
  refine ⟨hb, ?_⟩
  rintro ⟨q, rfl⟩
  apply hirr
  refine ⟨-(q + 1 / q), ?_⟩
  push_cast
  linarith
