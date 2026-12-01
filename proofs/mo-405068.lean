import OMAStatements.S_mo_405068
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_405068.main := by
  intro p m _ f g hf
  have hu : IsUnit f := MvPowerSeries.isUnit_iff_constantCoeff.mpr hf
  obtain ⟨u, rfl⟩ := hu
  refine ⟨g * ↑u⁻¹, by simp, fun q hq => ?_⟩
  rw [← hq]
  simp
