import OMAStatements.S_mo_266008
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_266008.main := by
  intro S f Y hS hY
  refine le_trans (Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)) hY
  · obtain ⟨hpp, hf0, hf1⟩ := hS p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have : f p / p ≤ f p := div_le_self hf0 (by linarith)
    exact inv_nonneg.2 (by linarith)
  · obtain ⟨hpp, hf0, hf1⟩ := hS p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have h1 : f p / p ≤ f p := div_le_self hf0 (by linarith)
    have h2 : 0 < 1 - f p := by linarith
    exact inv_anti₀ h2 (by linarith)
