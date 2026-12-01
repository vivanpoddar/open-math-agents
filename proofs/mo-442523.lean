import OMAStatements.S_mo_442523
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_442523.main := by
  intro a b N L ε ha hb hε
  refine ⟨Polynomial.C a + Polynomial.C b * Polynomial.X, ?_, ?_, ?_⟩
  · intro x
    simp [hε]
  · intro j hj
    have h0 : j ≠ 0 := by omega
    have h1 : 1 ≠ j := by omega
    simp [Polynomial.coeff_X, Polynomial.coeff_C, h0, h1]
  · simp [Finset.sum_range_succ]
    linarith
