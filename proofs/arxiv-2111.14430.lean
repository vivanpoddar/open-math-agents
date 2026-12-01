import OMAStatements.S_arxiv_2111_14430
import Mathlib

namespace OMA.P_arxiv_2111_14430

open Finset OMA.S_arxiv_2111_14430

theorem key (m : ℕ) (x G : ℕ → ℝ) :
    ∑ i ∈ range (2 * m + 1), G i * autoconv m x i =
      ∑ a ∈ range (m + 1), ∑ b ∈ range (m + 1), G (a + b) * (x a * x b) := by
  unfold autoconv
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b hb => ?_)
  have hab : a + b ∈ range (2 * m + 1) := by
    simp only [Finset.mem_range] at ha hb ⊢
    omega
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq, if_pos hab]

theorem part1 (m : ℕ) (x : ℕ → ℝ) :
    ∑ i ∈ range (2 * m + 1), autoconv m x i = (∑ j ∈ range (m + 1), x j) ^ 2 := by
  have h := key m x (fun _ => 1)
  simp only [one_mul] at h
  rw [h, sq, Finset.sum_mul_sum]

theorem autoconv_pos (m : ℕ) (x : ℕ → ℝ) (hx : ∀ j ≤ m, 0 < x j) (i : ℕ) (hi : i ≤ 2 * m) :
    0 < autoconv m x i := by
  unfold autoconv
  have hnn : ∀ a ∈ range (m + 1), ∀ b ∈ range (m + 1),
      0 ≤ (if a + b = i then x a * x b else 0) := by
    intro a ha b hb
    simp only [Finset.mem_range] at ha hb
    split_ifs
    · exact (mul_pos (hx a (by omega)) (hx b (by omega))).le
    · exact le_refl 0
  apply Finset.sum_pos'
  · intro a ha
    exact Finset.sum_nonneg (hnn a ha)
  · refine ⟨min i m, by simp only [Finset.mem_range]; omega, ?_⟩
    apply Finset.sum_pos' (hnn _ (by simp only [Finset.mem_range]; omega))
    refine ⟨i - min i m, by simp only [Finset.mem_range]; omega, ?_⟩
    rw [if_pos (by omega)]
    exact mul_pos (hx _ (by omega)) (hx _ (by omega))

end OMA.P_arxiv_2111_14430

open Finset OMA.S_arxiv_2111_14430 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2111_14430.main := by
  intro m x y
  refine ⟨OMA.P_arxiv_2111_14430.part1 m x, fun hx hy => ?_⟩
  have hA := OMA.P_arxiv_2111_14430.autoconv_pos m x hx
  have hS : 0 ≤ ∑ i ∈ range (2 * m + 1), y i :=
    Finset.sum_nonneg (fun i hi => hy i (by simp only [Finset.mem_range] at hi; omega))
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    unfold update
    apply mul_nonneg (mul_nonneg (hx j hj).le (one_div_nonneg.2 (Real.sqrt_nonneg _)))
    apply Finset.sum_nonneg
    intro l hl
    simp only [Finset.mem_range] at hl
    exact div_nonneg (mul_nonneg (hx l (by omega)).le (hy _ (by omega))) (hA _ (by omega)).le
  · unfold update
    set c := 1 / Real.sqrt (∑ i ∈ range (2 * m + 1), y i) with hc
    calc ∑ j ∈ range (m + 1), x j * c *
          ∑ l ∈ range (m + 1), x l * y (l + j) / autoconv m x (l + j)
        = ∑ j ∈ range (m + 1), ∑ l ∈ range (m + 1),
            c * ((y (l + j) / autoconv m x (l + j)) * (x l * x j)) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun l _ => ?_)
          ring
      _ = ∑ l ∈ range (m + 1), ∑ j ∈ range (m + 1),
            c * ((y (l + j) / autoconv m x (l + j)) * (x l * x j)) := Finset.sum_comm
      _ = c * ∑ l ∈ range (m + 1), ∑ j ∈ range (m + 1),
            (y (l + j) / autoconv m x (l + j)) * (x l * x j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun l _ => ?_)
          rw [Finset.mul_sum]
      _ = c * ∑ i ∈ range (2 * m + 1), (y i / autoconv m x i) * autoconv m x i := by
          rw [OMA.P_arxiv_2111_14430.key m x (fun i => y i / autoconv m x i)]
      _ = c * ∑ i ∈ range (2 * m + 1), y i := by
          congr 1
          refine Finset.sum_congr rfl (fun i hi => ?_)
          simp only [Finset.mem_range] at hi
          exact div_mul_cancel₀ _ (hA i (by omega)).ne'
      _ = Real.sqrt (∑ i ∈ range (2 * m + 1), y i) := by
          rw [hc, one_div_mul_eq_div, Real.div_sqrt]
  · intro hyA j hj
    unfold update
    have hsum : ∑ l ∈ range (m + 1), x l * y (l + j) / autoconv m x (l + j) =
        ∑ l ∈ range (m + 1), x l := by
      refine Finset.sum_congr rfl (fun l hl => ?_)
      simp only [Finset.mem_range] at hl
      rw [hyA _ (by omega), mul_div_assoc, div_self (hA _ (by omega)).ne', mul_one]
    have hS' : ∑ i ∈ range (2 * m + 1), y i = (∑ j ∈ range (m + 1), x j) ^ 2 := by
      rw [← OMA.P_arxiv_2111_14430.part1 m x]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      simp only [Finset.mem_range] at hi
      exact hyA i (by omega)
    have hX : 0 < ∑ j ∈ range (m + 1), x j :=
      Finset.sum_pos (fun j hj => hx j (by simp only [Finset.mem_range] at hj; omega))
        ⟨0, by simp⟩
    rw [hsum, hS', Real.sqrt_sq hX.le]
    field_simp
