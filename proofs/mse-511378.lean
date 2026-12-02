import OMAStatements.S_mse_511378
import Mathlib

open OMA.S_mse_511378 in
theorem OMA.solution : type_of% @OMA.S_mse_511378.main := by
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 3) := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3))
    simpa [Nat.cast_add, Nat.cast_one] using this
  have hnn : ∀ n : ℕ, 0 ≤ 1 / ((n : ℝ) + 1) ^ 3 := fun n => by positivity
  have hlo : (6 : ℝ) / 5 < zetaThree := by
    have h1 := hs.sum_le_tsum (Finset.range 20) (fun i _ => hnn i)
    have h2 : (6 : ℝ) / 5 < ∑ i ∈ Finset.range 20, 1 / ((i : ℝ) + 1) ^ 3 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat, Nat.cast_zero,
        Nat.cast_one]
      norm_num
    unfold zetaThree
    linarith
  have hstep : ∀ M : ℕ, ∑ n ∈ Finset.range (M + 3), 1 / ((n : ℝ) + 1) ^ 3 +
      1 / (2 * ((M : ℝ) + 3) * ((M : ℝ) + 4)) ≤ 1 + 1 / 8 + 1 / 27 + 1 / 24 := by
    intro M
    induction M with
    | zero =>
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    | succ M ih =>
      rw [show M + 1 + 3 = (M + 3) + 1 by ring, Finset.sum_range_succ]
      have key : 1 / (((M + 3 : ℕ) : ℝ) + 1) ^ 3 + 1 / (2 * (((M + 1 : ℕ) : ℝ) + 3) *
          (((M + 1 : ℕ) : ℝ) + 4)) ≤ 1 / (2 * ((M : ℝ) + 3) * ((M : ℝ) + 4)) := by
        push_cast
        have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
        rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        ring_nf
        nlinarith [hM, mul_nonneg hM hM, mul_nonneg (mul_nonneg hM hM) hM,
          mul_nonneg (mul_nonneg hM hM) (mul_nonneg hM hM)]
      linarith
  have hhi : zetaThree < (11 : ℝ) / 9 := by
    have hle : zetaThree ≤ 1 + 1 / 8 + 1 / 27 + 1 / 24 := by
      unfold zetaThree
      refine Real.tsum_le_of_sum_range_le hnn ?_
      intro M
      have h1 : ∑ i ∈ Finset.range M, 1 / ((i : ℝ) + 1) ^ 3 ≤
          ∑ i ∈ Finset.range (M + 3), 1 / ((i : ℝ) + 1) ^ 3 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun i _ _ => hnn i)
      have h2 := hstep M
      have h3 : 0 ≤ 1 / (2 * ((M : ℝ) + 3) * ((M : ℝ) + 4)) := by positivity
      linarith
    have : (1 : ℝ) + 1 / 8 + 1 / 27 + 1 / 24 < 11 / 9 := by norm_num
    linarith
  refine ⟨hlo, hhi, ?_⟩
  intro a b hb hb10 h
  rw [h] at hlo hhi
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_lt_div_iff₀ (by norm_num) hb'] at hlo
  rw [div_lt_div_iff₀ hb' (by norm_num)] at hhi
  have e1 : 6 * (b : ℤ) < a * 5 := by exact_mod_cast hlo
  have e2 : a * 9 < 11 * (b : ℤ) := by exact_mod_cast hhi
  interval_cases b <;> omega
