import OMAStatements.S_mo_421926
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_421926.main := by
  refine ⟨by decide, fun x y h => ?_⟩
  have hx : x ^ 2 ≤ 5 := by nlinarith [sq_nonneg y]
  have hy : y ^ 2 ≤ 5 := by nlinarith [sq_nonneg x]
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hc
    have : x ≤ -3 := by omega
    nlinarith
  · by_contra hc
    have : 3 ≤ x := by omega
    nlinarith
  · by_contra hc
    have : y ≤ -3 := by omega
    nlinarith
  · by_contra hc
    have : 3 ≤ y := by omega
    nlinarith
