import OMAStatements.S_mo_345359
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345359.main) := by
  intro h
  have hc : ringChar (ZMod 2) ≠ 0 := by rw [ZMod.ringChar_zmod_n]; norm_num
  obtain ⟨a, ha, hs⟩ := h (ZMod 2) hc 2 le_rfl
  have h0 : a 0 = 1 := by
    have := ha 0
    revert this
    generalize a 0 = x
    decide +revert
  have h1 : a 1 = 1 := by
    have := ha 1
    revert this
    generalize a 1 = x
    decide +revert
  rw [Fin.sum_univ_two, Fin.prod_univ_two, h0, h1] at hs
  exact absurd hs (by decide)
