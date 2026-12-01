import OMAStatements.S_wp_simple_continued_fraction
import Mathlib

namespace OMAscf

open OMA.S_wp_simple_continued_fraction

lemma key (n : ℕ) : 0 < (pair n).1 ∧ 0 < (pair n).2 ∧
    convergent n = ((pair n).1 : ℝ) / ((pair n).2 : ℝ) ∧
    (pair n).1 ^ 2 - 2 * (pair n).2 ^ 2 = (-1 : ℤ) ^ (n + 1) := by
  induction n with
  | zero => simp [pair, convergent]
  | succ n ih =>
    obtain ⟨hp, hq, hc, hpell⟩ := ih
    simp only [pair]
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · simp only [convergent]
      rw [hc]
      have hP : (0 : ℝ) < (pair n).1 := by exact_mod_cast hp
      have hQ : (0 : ℝ) < (pair n).2 := by exact_mod_cast hq
      push_cast
      field_simp
      ring
    · rw [pow_succ]
      linear_combination (-1 : ℤ) * hpell

end OMAscf

open OMAscf OMA.S_wp_simple_continued_fraction in
theorem OMA.solution : type_of% @OMA.S_wp_simple_continued_fraction.main := by
  intro n
  dsimp only
  obtain ⟨hp, hq, hc, hpell⟩ := key n
  refine ⟨hp, hq, hc, hpell, ?_⟩
  rw [hc]
  have hP : (0 : ℝ) < ((pair n).1 : ℝ) := by exact_mod_cast hp
  have hQ : (0 : ℝ) < ((pair n).2 : ℝ) := by exact_mod_cast hq
  have hpellR : (((pair n).1 : ℤ) : ℝ) ^ 2 - 2 * (((pair n).2 : ℤ) : ℝ) ^ 2 =
      (((-1 : ℤ) ^ (n + 1) : ℤ) : ℝ) := by exact_mod_cast hpell
  set P : ℝ := ((pair n).1 : ℝ) with hPdef
  set Q : ℝ := ((pair n).2 : ℝ) with hQdef
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have habs : |P ^ 2 - 2 * Q ^ 2| = 1 := by
    rw [hpellR]; push_cast; simp [abs_pow]
  have hQne : Q ≠ 0 := hQ.ne'
  have hPQ : P / Q * Q = P := div_mul_cancel₀ P hQne
  have hden : 0 < Q * (P + Q * Real.sqrt 2) := by positivity
  have e : P / Q - Real.sqrt 2 = (P ^ 2 - 2 * Q ^ 2) / (Q * (P + Q * Real.sqrt 2)) := by
    rw [eq_div_iff hden.ne']
    linear_combination (P + Q * Real.sqrt 2) * hPQ + (-Q ^ 2) * hs
  rw [e, abs_div, habs, abs_of_pos hden]
  apply one_div_lt_one_div_of_lt (by positivity)
  nlinarith
