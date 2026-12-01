import OMAStatements.S_mo_468450
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_468450.main := by
  intro C _ X Y g hg
  refine ⟨g X (𝟙 X), fun Z h => ?_, fun f hf => ?_⟩
  · rw [← hg h (𝟙 X), Category.comp_id]
  · have h1 := hf X (𝟙 X)
    rw [Category.id_comp] at h1
    exact h1.symm
