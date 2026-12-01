import OMAStatements.S_mo_173195
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_173195.main := by
  intro u hu
  have e : (fun n : ℕ => (1:ℝ)^(n*(n+1)/2) *
      (∏ i ∈ Finset.range n, (1+(1:ℝ)^(i+1))) * u^n) = fun n : ℕ => (2 * u) ^ n := by
    funext n
    simp [Finset.prod_const, mul_pow, one_add_one_eq_two]
  rw [e]
  exact hasSum_geometric_of_norm_lt_one hu
