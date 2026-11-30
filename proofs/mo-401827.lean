import OMAStatements.S_mo_401827
import Mathlib

open OMA.S_mo_401827

theorem OMA.solution : type_of% @OMA.S_mo_401827.main := by
  refine ⟨fun X _ S w => Iff.rfl, fun p => ⟨?_, ?_⟩⟩
  · constructor
    · intro h hnp
      have := h.2 false (by
        intro a ha
        rcases ha with ha | ha
        · rw [ha]
        · exact absurd ha hnp)
      exact absurd this (by decide)
    · intro hnn
      have hp : p := Classical.not_not.1 hnn
      refine ⟨fun a _ => Bool.le_true a, fun b hb => hb true (Or.inr hp)⟩
  · constructor
    · intro h
      obtain ⟨a, ha, hab⟩ := h.2 false (by decide)
      rcases ha with ha | ha
      · rw [ha] at hab; exact absurd le_rfl hab
      · exact ha
    · intro hp
      refine ⟨fun a _ => Bool.le_true a, fun b hb => ⟨true, Or.inr hp, hb⟩⟩
