import OMAStatements.S_mo_166116
import Mathlib

open OMA.S_mo_166116 in
theorem OMA.solution : type_of% @OMA.S_mo_166116.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [u, v]
  · simp [Fin.sum_univ_two, u, v]
  · rintro ⟨s, hs, q, hu, hv⟩
    have h1 : (0 : ℝ) = s * q 1 := by
      rw [← hu 1]
      simp [u]
    have h2 : (1 : ℝ) = s⁻¹ * q 1 := by
      rw [← hv 1]
      simp [v]
    have hq : q 1 = 0 := by
      rcases mul_eq_zero.mp h1.symm with h | h
      · exact absurd h hs
      · exact h
    rw [hq, mul_zero] at h2
    exact one_ne_zero h2
