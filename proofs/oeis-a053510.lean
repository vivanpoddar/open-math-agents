import OMAStatements.S_oeis_a053510
import Mathlib

namespace A053510Aux
theorem getD_lt (L : List ℕ) (hL : ∀ x ∈ L, x < 10) (m : ℕ) : L.getD m 0 < 10 := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : L[m]? with _ | x
  · simp
  · simpa using hL x (List.mem_of_getElem? h)
end A053510Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a053510.main := by
  intro n _ _
  unfold OMA.S_oeis_a053510.a
  refine A053510Aux.getD_lt _ ?_ _
  decide
