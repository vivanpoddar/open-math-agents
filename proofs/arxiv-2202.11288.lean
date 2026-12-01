import OMAStatements.S_arxiv_2202_11288
import Mathlib

open OMA.S_arxiv_2202_11288 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2202_11288.main := by
  intro n N a M hM i j hi hj
  have sel : ∀ (m : ℕ) (hm : m < 2 * n + 1) (h : Fin (2 * n + 1) → ℝ),
      (∑ p : Fin (2 * n + 1), if p.val = m then h p else 0) = h ⟨m, hm⟩ := by
    intro m hm h
    rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro e
      exact hb (Fin.ext e)
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  have key : ∀ (k : Fin n) (g : Fin (2 * n + 1) → ℝ),
      (∑ p, restriction n k p * g p) =
        g ⟨2 * k.val, by have := k.isLt; omega⟩ / 4
          + g ⟨2 * k.val + 1, by have := k.isLt; omega⟩ / 2
          + g ⟨2 * k.val + 2, by have := k.isLt; omega⟩ / 4 := by
    intro k g
    have hk := k.isLt
    have pw : ∀ p : Fin (2 * n + 1), restriction n k p * g p =
        (if p.val = 2 * k.val then g p / 4 else 0)
          + (if p.val = 2 * k.val + 1 then g p / 2 else 0)
          + (if p.val = 2 * k.val + 2 then g p / 4 else 0) := by
      intro p
      unfold restriction
      split_ifs <;> first | omega | ring
    simp only [pw, Finset.sum_add_distrib]
    rw [sel _ (by omega), sel _ (by omega), sel _ (by omega)]
  have hG : galerkin n M i j
      = 2 * ∑ q, restriction n j q * (∑ p, restriction n i p * M p q) := by
    unfold galerkin prolongation
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
    ring
  rw [hG, key j, key i, key i, key i]
  have hi' := i.isLt
  have hj' := j.isLt
  simp (disch := (simp only [Fin.val_mk]; omega)) only [hM]
  try simp only [Fin.val_mk]
  push_cast
  ring_nf
