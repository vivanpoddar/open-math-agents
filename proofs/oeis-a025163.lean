import OMAStatements.S_oeis_a025163
import Mathlib

open OMA.S_oeis_a025163 Polynomial

namespace OMA.P

noncomputable def p (n : ℕ) (t : ℝ) : ℝ := (legendrePoly n).eval t
noncomputable def d (n : ℕ) (t : ℝ) : ℝ := (derivative (legendrePoly n)).eval t
noncomputable def x : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))

lemma L_rec (n : ℕ) : legendrePoly (n + 2) =
    ((2 * (n : ℝ) + 3) / ((n : ℝ) + 2)) • (Polynomial.X * legendrePoly (n + 1)) -
      (((n : ℝ) + 1) / ((n : ℝ) + 2)) • legendrePoly n := by
  rw [legendrePoly]

lemma p_rec (n : ℕ) (t : ℝ) :
    ((n : ℝ) + 2) * p (n + 2) t
      = (2 * (n : ℝ) + 3) * (t * p (n + 1) t) - ((n : ℝ) + 1) * p n t := by
  have h : (n : ℝ) + 2 ≠ 0 := by positivity
  unfold p
  rw [L_rec]
  simp only [eval_sub, eval_smul, eval_mul, eval_X, smul_eq_mul]
  field_simp

lemma d_rec (n : ℕ) (t : ℝ) :
    ((n : ℝ) + 2) * d (n + 2) t
      = (2 * (n : ℝ) + 3) * (p (n + 1) t + t * d (n + 1) t) - ((n : ℝ) + 1) * d n t := by
  have h : (n : ℝ) + 2 ≠ 0 := by positivity
  unfold p d
  rw [L_rec]
  simp only [derivative_sub, derivative_smul, derivative_mul, derivative_X, eval_sub, eval_smul,
    eval_mul, eval_add, eval_X, eval_one, one_mul, smul_eq_mul]
  field_simp

lemma CE (n : ℕ) (t : ℝ) :
    t * d (n + 1) t - d n t = ((n : ℝ) + 1) * p (n + 1) t ∧
    (t ^ 2 - 1) * d (n + 1) t = ((n : ℝ) + 1) * (t * p (n + 1) t - p n t) := by
  induction n with
  | zero =>
    simp [p, d, legendrePoly]
    ring
  | succ n ih =>
    obtain ⟨hC, hE⟩ := ih
    have hp := p_rec n t
    have hB : d (n + 2) t = ((n : ℝ) + 2) * p (n + 1) t + t * d (n + 1) t := by
      have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
      apply mul_left_cancel₀ h2
      linear_combination d_rec n t + ((n : ℝ) + 1) * hC
    have e : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
    rw [e]
    show t * d (n + 2) t - d (n + 1) t = ((n : ℝ) + 2) * p (n + 2) t ∧
      (t ^ 2 - 1) * d (n + 2) t = ((n : ℝ) + 2) * (t * p (n + 2) t - p (n + 1) t)
    constructor
    · linear_combination t * hB + hE - hp
    · linear_combination (t ^ 2 - 1) * hB + t * hE - t * hp

lemma K2 (k : ℕ) : (2 : ℝ) ^ ((3 * ((k + 2 : ℕ) : ℝ)) / 2 - 1)
    = (2 : ℝ) ^ ((3 * (k : ℝ)) / 2 - 1) * 8 := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have e : (3 * ((k + 2 : ℕ) : ℝ)) / 2 - 1 = ((3 * (k : ℝ)) / 2 - 1) + ((3 : ℕ) : ℝ) := by
    push_cast; ring
  rw [e, Real.rpow_add h2, Real.rpow_natCast]
  norm_num

lemma K1 (k : ℕ) : (2 : ℝ) ^ ((3 * ((k + 1 : ℕ) : ℝ)) / 2 - 1)
    = (2 : ℝ) ^ ((3 * (k : ℝ)) / 2 - 1) * (4 * x) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have e : (3 * ((k + 1 : ℕ) : ℝ)) / 2 - 1
      = ((3 * (k : ℝ)) / 2 - 1) + ((2 : ℕ) : ℝ) + (-(1 / 2 : ℝ)) := by
    push_cast; ring
  rw [e, Real.rpow_add h2, Real.rpow_add h2, Real.rpow_natCast]
  unfold x
  ring

lemma a_eq (k : ℕ) : a k = -(2 : ℝ) ^ ((3 * (k : ℝ)) / 2 - 1) * x * d k x := rfl

end OMA.P

open OMA.P in
theorem OMA.solution : type_of% @OMA.S_oeis_a025163.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have e1 : m + 2 - 1 = m + 1 := by omega
  have e2 : m + 2 - 2 = m := by omega
  rw [e1, e2, a_eq, a_eq, a_eq, K2, K1]
  have R1 := d_rec m x
  have R2 := (CE m x).1
  have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
  apply mul_left_cancel₀ h2
  push_cast
  linear_combination (8 * (2 : ℝ) ^ ((3 * (m : ℝ)) / 2 - 1) * x) *
    (((m : ℝ) + 1) * R1 - (2 * (m : ℝ) + 3) * R2)
