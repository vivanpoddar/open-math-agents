import OMAStatements.S_mo_250339
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_250339.main := by
  intro a b ha hb
  set r : ℝ := 1 / b with hr
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one (by linarith)]; exact hb
  have ha0 : 0 < a := by linarith
  have hpos : ∀ i : ℕ, 0 < a ^ i * r ^ (2 ^ i) := fun i => by positivity
  have hratio : ∀ i : ℕ, ‖a ^ (i + 1) * r ^ (2 ^ (i + 1))‖ / ‖a ^ i * r ^ (2 ^ i)‖
      = a * r ^ (2 ^ i) := by
    intro i
    rw [Real.norm_of_nonneg (hpos (i + 1)).le, Real.norm_of_nonneg (hpos i).le]
    rw [div_eq_iff (hpos i).ne']
    rw [pow_succ 2 i, mul_two, pow_add, pow_succ]
    ring
  have h2 : Tendsto (fun i : ℕ => 2 ^ i) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have h3 : Tendsto (fun i : ℕ => r ^ (2 ^ i)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).comp h2
  have h4 : Tendsto (fun i : ℕ => a * r ^ (2 ^ i)) atTop (𝓝 0) := by
    simpa using h3.const_mul a
  refine summable_of_ratio_test_tendsto_lt_one (l := 0) zero_lt_one
    (Eventually.of_forall fun i => (hpos i).ne') ?_
  simp only [hratio]
  exact h4
