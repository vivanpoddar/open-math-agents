import OMAStatements.S_arxiv_2509_06152
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_06152.main := by
  constructor
  · intro s
    have hd := Complex.Gamma_mul_Gamma_add_half (s / 2)
    rw [show s / 2 + 1 / 2 = (s + 1) / 2 by ring, show 2 * (s / 2) = s by ring] at hd
    have h2 : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]
    rw [h2] at hd
    rw [mul_assoc, hd]
    have h2pi : (2 * (Real.pi : ℂ)) ^ (-s) = (2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-s) := by
      have := Complex.mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le (-s)
      push_cast at this
      exact this
    rw [h2pi]
    ring
  · have h := Real.Gamma_mul_Gamma_one_sub (1 / 3)
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, show Real.pi * (1 / 3) = Real.pi / 3 by ring,
      Real.sin_pi_div_three] at h
    rw [mul_comm, h]
    have : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    field_simp
