import OMAStatements.S_mo_324640
import Mathlib

open MvPolynomial OMA.S_mo_324640

theorem OMA.solution : type_of% @OMA.S_mo_324640.main := by
  intro K _ _ a b c d e x y
  have hG : gM (minorMatrix (cat a b c d e)) x y =
      a * c * x ^ 4 / 6 + a * d * x ^ 3 * y / 2 + a * e * x ^ 2 * y ^ 2 - b ^ 2 * x ^ 4 / 16 -
        b * c * x ^ 3 * y / 12 + b * d * x ^ 2 * y ^ 2 / 8 + b * e * x * y ^ 3 / 2 -
        c ^ 2 * x ^ 2 * y ^ 2 / 12 - c * d * x * y ^ 3 / 12 + c * e * y ^ 4 / 6 -
        d ^ 2 * y ^ 4 / 16 := by
    unfold gM minorMatrix cat
    simp only [Fin.sum_univ_three, Matrix.of_apply, Matrix.det_fin_two, Matrix.submatrix_apply]
    simp [Fin.succAbove, Fin.lt_def]
    ring
  refine ⟨?_, ?_⟩
  · rw [hG]
    unfold explicitH
    ring
  · rw [hG]
    have pn : ∀ (i : Fin 2) (m : ℕ), pderiv i ((m : MvPolynomial (Fin 2) K)) = 0 := fun i m => by
      rw [← map_natCast C, pderiv_C]
    have p2 : ∀ i : Fin 2, pderiv i (2 : MvPolynomial (Fin 2) K) = 0 := fun i => by
      exact_mod_cast pn i 2
    have p3 : ∀ i : Fin 2, pderiv i (3 : MvPolynomial (Fin 2) K) = 0 := fun i => by
      exact_mod_cast pn i 3
    have p4 : ∀ i : Fin 2, pderiv i (4 : MvPolynomial (Fin 2) K) = 0 := fun i => by
      exact_mod_cast pn i 4
    unfold hessDet quartic
    simp only [map_add, map_sub, map_mul, map_pow, Derivation.leibniz, Derivation.leibniz_pow,
      pderiv_X, pderiv_C, smul_eq_mul, Pi.single_apply, nsmul_eq_mul, p2, p3, p4]
    simp [p2, p3, p4]
    ring
