import OMAStatements.S_mse_1542692
import Mathlib

open OMA.S_mse_1542692 in
theorem OMA.solution : type_of% @OMA.S_mse_1542692.main := by
  have hsum : ∀ n : ℕ, ∑ i ∈ Finset.range n, area i = 1 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      unfold area
      push_cast
      field_simp
      ring
  refine ⟨hsum, ?_⟩
  have hnn : ∀ i, 0 ≤ area i := fun i => by unfold area; positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  simp_rw [hsum]
  have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_sub (1 : ℝ)
  simpa using this
