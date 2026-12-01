import OMAStatements.S_mo_410216
import Mathlib

namespace OMA.P_mo_410216

lemma not_unit (p : Polynomial ℚ) (hp : p.natDegree = 2) : ¬ IsUnit p := by
  intro hu
  have := Polynomial.natDegree_eq_zero_of_isUnit hu
  omega

end OMA.P_mo_410216

theorem OMA.solution : type_of% @OMA.S_mo_410216.main := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨Polynomial.C (-1 / 2), Polynomial.C (1 / 4) * Polynomial.X, ?_⟩
    apply Polynomial.funext
    intro r
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_one,
      Polynomial.eval_ofNat]
    ring
  · ring
  · apply OMA.P_mo_410216.not_unit
    compute_degree!
  · apply OMA.P_mo_410216.not_unit
    compute_degree!
