import OMAStatements.S_mse_4655227
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4655227.main := by
  set θ := Real.arccos (1 / 3) with hθ
  have hc : Real.cos θ = 1 / 3 := Real.cos_arccos (by norm_num) (by norm_num)
  have h0 : 0 ≤ θ := Real.arccos_nonneg _
  have hpi : θ ≤ Real.pi := Real.arccos_le_pi _
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    rw [not_lt] at h
    have := Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) h
    rw [Real.cos_pi_div_three, hc] at this
    norm_num at this
  · by_contra h
    rw [not_lt] at h
    have h25 : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
      rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul,
        Real.cos_pi_div_five]
      have : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      nlinarith
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hpi h
    rw [h25, hc] at this
    have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 5]
  · have key : ∀ k : ℕ, ∃ a b : ℤ, a % 3 ≠ 0 ∧ b % 3 ≠ 0 ∧
        Real.cos (k * θ) = a / 3 ^ k ∧ Real.cos ((k + 1) * θ) = b / 3 ^ (k + 1) := by
      intro k
      induction k with
      | zero => exact ⟨1, 1, by norm_num, by norm_num, by simp, by simp [hc]⟩
      | succ k ih =>
        obtain ⟨a, b, ha, hb, h1, h2⟩ := ih
        refine ⟨b, 2 * b - 9 * a, hb, by omega, by push_cast; exact h2, ?_⟩
        have hrec : Real.cos (((k : ℝ) + 1 + 1) * θ) =
            2 * Real.cos θ * Real.cos (((k : ℝ) + 1) * θ) - Real.cos ((k : ℝ) * θ) := by
          have e1 := Real.cos_add (((k : ℝ) + 1) * θ) θ
          have e2 := Real.cos_sub (((k : ℝ) + 1) * θ) θ
          rw [show ((k : ℝ) + 1) * θ + θ = ((k : ℝ) + 1 + 1) * θ by ring] at e1
          rw [show ((k : ℝ) + 1) * θ - θ = (k : ℝ) * θ by ring] at e2
          linarith
        push_cast
        rw [hrec, hc, h1, h2]
        field_simp
        ring
    intro n hn
    obtain ⟨a, b, ha, _, h1, _⟩ := key n
    rw [hn, Real.cos_two_pi] at h1
    have h3 : (a : ℝ) = 3 ^ n := by
      have : (0 : ℝ) < 3 ^ n := by positivity
      field_simp at h1
      linarith
    have h4 : a = 3 ^ n := by exact_mod_cast h3
    rcases Nat.eq_zero_or_pos n with hn0 | hn0
    · subst hn0
      simp at hn
      all_goals linarith [Real.pi_pos]
    · apply ha
      rw [h4]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [pow_succ]
      simp
