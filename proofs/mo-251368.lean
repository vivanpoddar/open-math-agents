import OMAStatements.S_mo_251368
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_251368.main := by
  intro z hz
  set c := Real.log z with hc
  have hterm : ∀ n : ℕ, z ^ (((harmonic (n + 1) : ℚ)) : ℝ)
      = Real.exp (((harmonic (n + 1) : ℚ) : ℝ) * c) := by
    intro n; rw [Real.rpow_def_of_pos hz, mul_comm]
  have hlo : ∀ n : ℕ, Real.log ((n : ℝ) + 2) ≤ ((harmonic (n + 1) : ℚ) : ℝ) := by
    intro n
    have := log_add_one_le_harmonic (n + 1)
    push_cast at this
    convert this using 2
    ring
  have hhi : ∀ n : ℕ, ((harmonic (n + 1) : ℚ) : ℝ) ≤ 1 + Real.log ((n : ℝ) + 1) := by
    intro n
    have := harmonic_le_one_add_log (n + 1)
    push_cast at this
    exact this
  constructor
  · intro hs
    by_contra hge
    push_neg at hge
    have hc1 : -1 ≤ c := by
      rw [hc]
      have := Real.log_le_log (Real.exp_pos _) hge
      rwa [Real.log_exp] at this
    obtain ⟨K, hK, hKle⟩ : ∃ K : ℝ, 0 < K ∧
        ∀ n : ℕ, K / ((n : ℝ) + 1) ≤ z ^ (((harmonic (n + 1) : ℚ)) : ℝ) := by
      by_cases h0 : 0 ≤ c
      · refine ⟨1, one_pos, fun n => ?_⟩
        rw [hterm]
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hH : 0 ≤ ((harmonic (n + 1) : ℚ) : ℝ) :=
          le_trans (Real.log_nonneg (by linarith)) (hlo n)
        have h1 : 1 ≤ Real.exp (((harmonic (n + 1) : ℚ) : ℝ) * c) :=
          Real.one_le_exp (mul_nonneg hH h0)
        have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
        calc 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by linarith)]; exact hn
          _ ≤ _ := h1
      · push_neg at h0
        refine ⟨Real.exp c, Real.exp_pos c, fun n => ?_⟩
        rw [hterm]
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by linarith
        have hL : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
        have key : c - Real.log ((n : ℝ) + 1) ≤ ((harmonic (n + 1) : ℚ) : ℝ) * c := by
          nlinarith [mul_nonneg (sub_nonneg.2 (hhi n)) (neg_nonneg.2 h0.le),
            mul_nonneg hL (by linarith : (0 : ℝ) ≤ c + 1)]
        calc Real.exp c / ((n : ℝ) + 1) = Real.exp (c - Real.log ((n : ℝ) + 1)) := by
              rw [Real.exp_sub, Real.exp_log hn]
          _ ≤ _ := Real.exp_le_exp.2 key
    have hs2 : Summable (fun n : ℕ => K / ((n : ℝ) + 1)) :=
      Summable.of_nonneg_of_le (fun n => by positivity) hKle hs
    have hs3 : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
      refine (hs2.mul_left (1 / K)).congr (fun n => ?_)
      field_simp
    have hs4 : Summable (fun n : ℕ => 1 / (n : ℝ)) := by
      rw [← summable_nat_add_iff 1]
      push_cast
      exact hs3
    exact Real.not_summable_one_div_natCast hs4
  · intro hlt
    have hc1 : c < -1 := by
      rw [hc]
      have := Real.log_lt_log hz hlt
      rwa [Real.log_exp] at this
    have hsum : Summable (fun n : ℕ => ((n : ℝ) + 2) ^ c) := by
      have h := Real.summable_nat_rpow.2 hc1
      refine ((summable_nat_add_iff 2).2 h).congr (fun n => ?_)
      push_cast
      rfl
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hsum
    rw [hterm, Real.rpow_def_of_pos (by positivity)]
    apply Real.exp_le_exp.2
    nlinarith [mul_nonneg (sub_nonneg.2 (hlo n)) (by linarith : (0 : ℝ) ≤ -c)]
