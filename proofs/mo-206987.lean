import OMAStatements.S_mo_206987
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_206987.main := by
  intro Ω _ μ _ θ θhat score hd hds h1 K hK hb
  have habs : ∫ ω, |(θhat ω - θ) * score ω| ∂μ ≤ ∫ ω, K * |θhat ω - θ| ∂μ := by
    apply integral_mono_ae hds.abs (hd.abs.const_mul K)
    filter_upwards [hb] with ω hω
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hω (abs_nonneg _)
  have hle : (1 : ℝ) ≤ ∫ ω, |(θhat ω - θ) * score ω| ∂μ := by
    rw [← h1]
    exact le_trans (le_abs_self _) (abs_integral_le_integral_abs)
  rw [integral_const_mul] at habs
  rw [div_le_iff₀ hK]
  linarith
