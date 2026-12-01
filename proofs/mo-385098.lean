import OMAStatements.S_mo_385098
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_385098.main := by
  refine ⟨fun z hz => ?_, fun ε hε => ?_⟩
  · have hne : 1 + z ≠ 0 := by
      intro h
      have hz1 : z = -1 := by linear_combination h
      rw [hz1] at hz
      simp at hz
    exact pow_pos (norm_pos_iff.mpr hne) 2
  · have hδ0 : 0 < min (1 / 2 : ℝ) (ε / 2) := lt_min (by norm_num) (by linarith)
    have hδ1 : min (1 / 2 : ℝ) (ε / 2) ≤ 1 / 2 := min_le_left _ _
    have hδ2 : min (1 / 2 : ℝ) (ε / 2) ≤ ε / 2 := min_le_right _ _
    refine ⟨((min (1 / 2 : ℝ) (ε / 2) - 1 : ℝ) : ℂ), ?_, ?_⟩
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      linarith
    · have e : (1 : ℂ) + ((min (1 / 2 : ℝ) (ε / 2) - 1 : ℝ) : ℂ)
          = ((min (1 / 2 : ℝ) (ε / 2) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0]
      nlinarith
