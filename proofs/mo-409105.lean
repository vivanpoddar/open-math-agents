import OMAStatements.S_mo_409105
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_409105.main := by
  ext y
  simp only [Set.mem_setOf_eq]
  constructor
  · intro h
    apply h 0 1
    intro a ha
    have ha' : |a 0| + |a 1| ≤ 1 := ha
    rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one]
    intro i
    fin_cases i
    · show dist (a 0) ((0 : Fin 2 → ℝ) 0) ≤ 1
      rw [Real.dist_eq, Pi.zero_apply, sub_zero]
      linarith [abs_nonneg (a 1)]
    · show dist (a 1) ((0 : Fin 2 → ℝ) 1) ≤ 1
      rw [Real.dist_eq, Pi.zero_apply, sub_zero]
      linarith [abs_nonneg (a 0)]
  · intro hy x r hsub
    have hr : 0 ≤ r := by
      have h0 := hsub (show (0 : Fin 2 → ℝ) ∈ {a : Fin 2 → ℝ | |a 0| + |a 1| ≤ 1} by simp)
      exact le_trans dist_nonneg (Metric.mem_closedBall.mp h0)
    have hy' := (dist_pi_le_iff zero_le_one).mp (Metric.mem_closedBall.mp hy)
    have e : ∀ p : Fin 2 → ℝ, |p 0| + |p 1| ≤ 1 → ∀ i, dist (p i) (x i) ≤ r :=
      fun p hp => (dist_pi_le_iff hr).mp (Metric.mem_closedBall.mp (hsub hp))
    rw [Metric.mem_closedBall, dist_pi_le_iff hr]
    intro i
    fin_cases i
    · show dist (y 0) (x 0) ≤ r
      have h1 := e ![1, 0] (by simp) 0
      have h2 := e ![-1, 0] (by simp) 0
      have h3 := hy' 0
      simp only [Real.dist_eq, Matrix.cons_val_zero, Pi.zero_apply, sub_zero] at h1 h2 h3
      rw [Real.dist_eq, abs_le]
      rw [abs_le] at h1 h2 h3
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
    · show dist (y 1) (x 1) ≤ r
      have h1 : dist (1 : ℝ) (x 1) ≤ r := e ![0, 1] (by simp) 1
      have h2 : dist (-1 : ℝ) (x 1) ≤ r := e ![0, -1] (by simp) 1
      have h3 : dist (y 1) 0 ≤ 1 := hy' 1
      rw [Real.dist_eq] at h1 h2 h3
      rw [sub_zero] at h3
      rw [Real.dist_eq, abs_le]
      rw [abs_le] at h1 h2 h3
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
