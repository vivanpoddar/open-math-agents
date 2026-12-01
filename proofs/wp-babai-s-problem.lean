import OMAStatements.S_wp_babai_s_problem
import Mathlib

namespace BabaiAux

open OMA.S_wp_babai_s_problem

theorem cases_of (S : Finset (Fin 5)) (h0 : 0 ∉ S) (hs : ∀ x : Fin 5, x ∈ S ↔ -x ∈ S) :
    S = ∅ ∨ S = {1, 4} ∨ S = {2, 3} ∨ S = {1, 2, 3, 4} := by
  revert S
  decide +kernel

end BabaiAux

theorem OMA.solution : type_of% @OMA.S_wp_babai_s_problem.main := by
  intro S T hS hT sS sT f hf
  rcases BabaiAux.cases_of S hS sS with rfl | rfl | rfl | rfl <;>
  rcases BabaiAux.cases_of T hT sT with rfl | rfl | rfl | rfl <;>
  first
    | exact ⟨1, by decide, by decide⟩
    | exact ⟨2, by decide, by decide⟩
    | exact ⟨3, by decide, by decide⟩
    | (exfalso; revert f; decide +kernel)
