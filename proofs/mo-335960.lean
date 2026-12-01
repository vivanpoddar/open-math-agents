import OMAStatements.S_mo_335960
import Mathlib

open OMA.S_mo_335960

theorem OMA.solution : type_of% @OMA.S_mo_335960.main := by
  intro n
  induction n with
  | zero =>
    intro x hx
    have hx0 : x ≠ 0 := by positivity
    simp only [fraction, partialSum, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    field_simp
    ring
  | succ n ih =>
    intro x hx
    have hxp : 0 < x := by linarith
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hdiv : ((n : ℝ) + 2) / x ≤ ((n : ℝ) + 2) / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hx
    have hy2 : 2 ≤ (n : ℝ) + 4 - ((n : ℝ) + 2) / x := by linarith
    have hstep : fraction (n + 1) x = fraction n ((n : ℝ) + 4 - ((n : ℝ) + 2) / x) := rfl
    rw [hstep, ih _ hy2]
    have hps : partialSum (n + 1 + 1) = partialSum (n + 1) + 1 / ((n + 1 + 1).factorial : ℝ) := by
      simp only [partialSum]
      rw [Finset.sum_range_succ _ (n + 1 + 1)]
    rw [hps, Nat.factorial_succ (n + 1)]
    have hF : (0 : ℝ) < ((n + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have h1 : (n : ℝ) + 4 - ((n : ℝ) + 2) / x - 1 = (((n : ℝ) + 3) * x - ((n : ℝ) + 2)) / x := by
      field_simp
      ring
    have hD : 0 < ((n : ℝ) + 2) * x - ((n : ℝ) + 1) := by nlinarith
    have h2 : (((n + 1 : ℕ) : ℝ)) * ((n : ℝ) + 4 - ((n : ℝ) + 2) / x) + 1 - (((n + 1 : ℕ) : ℝ))
        = ((n : ℝ) + 2) * (((n : ℝ) + 2) * x - ((n : ℝ) + 1)) / x := by
      push_cast
      field_simp
      ring
    rw [h1, h2]
    have hD' : (((n + 1 + 1 : ℕ) : ℝ)) * x + 1 - (((n + 1 + 1 : ℕ) : ℝ))
        = ((n : ℝ) + 2) * x - ((n : ℝ) + 1) := by
      push_cast
      ring
    rw [hD']
    have hD0 : ((n : ℝ) + 2) * x - ((n : ℝ) + 1) ≠ 0 := hD.ne'
    have hx0 : x ≠ 0 := hxp.ne'
    have hF0 : ((n + 1).factorial : ℝ) ≠ 0 := hF.ne'
    have hc : (((n + 1 + 1) * (n + 1).factorial : ℕ) : ℝ) = ((n : ℝ) + 2) * ((n + 1).factorial : ℝ) := by
      push_cast
      ring
    have hnum : ((n : ℝ) + 3) * x - ((n : ℝ) + 2) = (((n : ℝ) + 2) * x - ((n : ℝ) + 1)) + (x - 1) := by ring
    rw [hc, hnum]
    generalize ((n : ℝ) + 2) * x - ((n : ℝ) + 1) = D at *
    generalize ((n + 1).factorial : ℝ) = F at *
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
