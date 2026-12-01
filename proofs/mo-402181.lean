import OMAStatements.S_mo_402181
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402181.main := by
  intro y t w h
  refine ⟨?_, ?_⟩
  · have h2 := ((h.pow 2).sub_const y).pow 2
    exact h2.congr_deriv (by norm_num <;> ring)
  · have e : -16 * (w t) ^ 2 * ((w t) ^ 2 - y) ^ 2
        = -(16 * ((w t) ^ 2 * ((w t) ^ 2 - y) ^ 2)) := by ring
    rw [e]
    exact neg_nonpos.mpr (by positivity)
