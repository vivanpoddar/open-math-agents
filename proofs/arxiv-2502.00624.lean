import OMAStatements.S_arxiv_2502_00624
import Mathlib

namespace Arxiv250200624Aux
open Matrix

theorem pow_entry_zero {K : Type} [Field K] {m : ℕ} (N : Matrix (Fin m) (Fin m) K)
    (hN : ∀ i j, i ≤ j → N i j = 0) :
    ∀ k : ℕ, ∀ i j : Fin m, i.val < j.val + k → (N ^ k) i j = 0 := by
  intro k
  induction k with
  | zero =>
    intro i j hij
    rw [pow_zero, Matrix.one_apply_ne]
    intro h
    subst h
    omega
  | succ k ih =>
    intro i j hij
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : l ≤ j
    · rw [hN l j hl, mul_zero]
    · rw [ih i l (by
        have : j.val < l.val := by
          rw [Fin.le_def] at hl
          omega
        omega), zero_mul]

theorem pow_m_zero {K : Type} [Field K] {m : ℕ} (N : Matrix (Fin m) (Fin m) K)
    (hN : ∀ i j, i ≤ j → N i j = 0) : N ^ m = 0 := by
  ext i j
  rw [pow_entry_zero N hN m i j (by omega)]
  rfl

theorem inv_one_add {K : Type} [Field K] {m : ℕ} (N : Matrix (Fin m) (Fin m) K)
    (hN : ∀ i j, i ≤ j → N i j = 0) :
    (1 + N) * ∑ k ∈ Finset.range m, (-N) ^ k = 1 := by
  have h := mul_neg_geom_sum (-N) m
  rw [sub_neg_eq_add] at h
  rw [h]
  have hn : (-N) ^ m = 0 := pow_m_zero (-N) (by
    intro i j hij
    rw [Matrix.neg_apply, hN i j hij, neg_zero])
  rw [hn, sub_zero]

end Arxiv250200624Aux

open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2502_00624.main := by
  intro K _ m L d hL hd
  intro D
  have hDinv : D⁻¹ = diagonal (fun i => (d i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    show diagonal d * diagonal (fun i => (d i)⁻¹) = 1
    rw [Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (hd i)
  refine ⟨?_, ?_⟩
  · exact Matrix.inv_eq_right_inv (Arxiv250200624Aux.inv_one_add L hL)
  · apply Matrix.inv_eq_right_inv
    have hM : ∀ i j, i ≤ j → (D⁻¹ * L) i j = 0 := by
      intro i j hij
      rw [hDinv, Matrix.diagonal_mul, hL i j hij, mul_zero]
    have hDD : D * D⁻¹ = 1 := by
      rw [hDinv]
      show diagonal d * diagonal (fun i => (d i)⁻¹) = 1
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      exact mul_inv_cancel₀ (hd i)
    have hsplit : D + L = D * (1 + D⁻¹ * L) := by
      rw [mul_add, mul_one, ← mul_assoc, hDD, one_mul]
    rw [hsplit, ← mul_assoc, mul_assoc D, Arxiv250200624Aux.inv_one_add _ hM, mul_one, hDD]
