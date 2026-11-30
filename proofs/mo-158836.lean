import OMAStatements.S_mo_158836
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_158836.main := by
  intro p k hp hk x
  simp only [Algebra.trace_self_apply]
  constructor
  · rintro ⟨h, -⟩
    exact h
  · rintro rfl
    exact ⟨rfl, zero_pow hk.ne'⟩
