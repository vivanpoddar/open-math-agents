import OMAStatements.S_mo_400809
import Mathlib

open Set OMA.S_mo_400809

theorem OMA.solution : type_of% @OMA.S_mo_400809.main := by
  intro t h₀ h₁
  have hset : A \ B t = Ioc t 1 ×ˢ Icc 0 1 := by
    ext ⟨x, y⟩
    simp only [A, B, mem_diff, mem_prod, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨hx0, hx1⟩, hy⟩, hn⟩
      refine ⟨⟨?_, hx1⟩, hy⟩
      by_contra h
      exact hn ⟨⟨hx0, le_of_not_gt h⟩, hy⟩
    · rintro ⟨⟨hx0, hx1⟩, hy⟩
      exact ⟨⟨⟨by linarith, hx1⟩, hy⟩, fun h => by linarith [h.1.2]⟩
  have hfr : frontier (A \ B t) = closure (Ioc t 1) ×ˢ frontier (Icc (0 : ℝ) 1) ∪
      frontier (Ioc t 1) ×ˢ closure (Icc (0 : ℝ) 1) := by
    rw [hset, frontier_prod_eq]
  have hcI : closure (Ioc t 1) = Icc t 1 := closure_Ioc (ne_of_lt h₁)
  have hfI : frontier (Ioc t 1) = {t, 1} := frontier_Ioc h₁
  have hc01 : closure (Icc (0 : ℝ) 1) = Icc 0 1 := closure_Icc 0 1
  have hf01 : frontier (Icc (0 : ℝ) 1) = {0, 1} := frontier_Icc (by norm_num)
  refine ⟨t, 0, 1 - t, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfr, hcI, hfI, hc01, hf01]; right
    simp only [mem_prod, mem_insert_iff, mem_singleton_iff, mem_Icc]
    exact ⟨Or.inl trivial, by norm_num⟩
  · rw [hfr, hcI, hfI, hc01, hf01]; right
    simp only [mem_prod, mem_insert_iff, mem_singleton_iff, mem_Icc]
    exact ⟨Or.inr (by ring), by norm_num⟩
  · rw [hfr, hcI, hfI, hc01, hf01]; right
    simp only [mem_prod, mem_insert_iff, mem_singleton_iff, mem_Icc]
    exact ⟨Or.inl trivial, by constructor <;> linarith⟩
  · rw [hfr, hcI, hfI, hc01, hf01]; right
    simp only [mem_prod, mem_insert_iff, mem_singleton_iff, mem_Icc]
    exact ⟨Or.inr (by ring), by constructor <;> linarith⟩
  · simp only [B, mem_prod, mem_Icc, not_and, not_le]
    intro _; linarith
