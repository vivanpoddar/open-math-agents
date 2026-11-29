import OMAStatements.S_mo_176831
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_176831.main := by
  intro q hq
  have hq4 : 0 < q ^ 4 := by positivity
  refine ⟨?_, ?_⟩
  · rintro ⟨r, hr⟩
    nlinarith [sq_nonneg r]
  · intro hirr
    have hfac : ((X : ℚ[X]) ^ 4 - C (-4 * q ^ 4)) =
        (X ^ 2 + C (2 * q) * X + C (2 * q ^ 2)) * (X ^ 2 - C (2 * q) * X + C (2 * q ^ 2)) := by
      simp only [map_mul, map_neg, map_pow, map_ofNat]
      ring
    rw [hfac] at hirr
    have hm1 : (X ^ 2 + C (2 * q) * X + C (2 * q ^ 2) : ℚ[X]).natDegree = 2 := by
      compute_degree!
    have hm2 : (X ^ 2 - C (2 * q) * X + C (2 * q ^ 2) : ℚ[X]).natDegree = 2 := by
      compute_degree!
    rcases hirr.isUnit_or_isUnit rfl with h | h
    · have := Polynomial.natDegree_eq_zero_of_isUnit h; omega
    · have := Polynomial.natDegree_eq_zero_of_isUnit h; omega
