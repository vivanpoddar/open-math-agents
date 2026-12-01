import OMAStatements.S_oeis_a074760
import Mathlib

namespace A074760Aux
theorem get_lt (L : List ℕ) (hL : ∀ x ∈ L, x < 10) (m : ℕ) : (L[m]?).getD 0 < 10 := by
  rcases h : L[m]? with _ | x
  · simp
  · simpa using hL x (List.mem_of_getElem? h)
end A074760Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a074760.main := by
  intro n
  unfold OMA.S_oeis_a074760.a
  refine A074760Aux.get_lt _ ?_ _
  decide
