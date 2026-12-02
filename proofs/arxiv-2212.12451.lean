import OMAStatements.S_arxiv_2212_12451
import Mathlib

namespace OMA.P_arxiv_2212_12451

theorem sq_comm {R : Type} [Ring R] (x y : R) (h : x * y = -(y * x)) : x ^ 2 * y = y * x ^ 2 := by
  calc x ^ 2 * y = x * (x * y) := by rw [sq, mul_assoc]
    _ = -((x * y) * x) := by rw [mul_assoc x y x, ← mul_neg, ← h]
    _ = y * x ^ 2 := by rw [h, neg_mul, neg_neg, sq, mul_assoc]

theorem anti_odd {R : Type} [Ring R] (x y : R) (h : x * y = -(y * x)) (m : ℕ) :
    x ^ (2 * m + 1) * y = -(y * x ^ (2 * m + 1)) := by
  have hc : ∀ m : ℕ, (x ^ 2) ^ m * y = y * (x ^ 2) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, mul_assoc, sq_comm x y h, ← mul_assoc, ih, mul_assoc]
  rw [pow_succ, pow_mul, mul_assoc, h, mul_neg, ← mul_assoc, hc m, mul_assoc]

theorem pairsum {R : Type} [AddCommGroup R] {n : ℕ} (f : Fin n → Fin n → R)
    (hf : ∀ i j, i ≠ j → f i j + f j i = 0) : ∑ i, ∑ j, f i j = ∑ i, f i i := by
  classical
  rw [← Finset.sum_product' (s := Finset.univ) (t := Finset.univ) (f := fun i j => f i j)]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun p : Fin n × Fin n => p.1 = p.2)]
  have hoff : ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => ¬ p.1 = p.2),
      f p.1 p.2 = 0 := by
    apply Finset.sum_involution (fun p _ => (p.2, p.1))
    · intro p hp
      simp only [Finset.mem_filter] at hp
      exact hf p.1 p.2 hp.2
    · intro p hp _ h
      simp only [Finset.mem_filter] at hp
      apply hp.2
      exact (congrArg Prod.fst h).symm
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
      exact fun h => hp h.symm
    · intro p _; rfl
  rw [hoff, add_zero, Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  simp

end OMA.P_arxiv_2212_12451

open OMA.P_arxiv_2212_12451 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2212_12451.main := by
  intro R _ n M hM k hk
  obtain ⟨m, rfl⟩ := hk
  rw [sq (∑ i, M i ^ (2 * m + 1)), Finset.sum_mul_sum]
  rw [pairsum (fun i j => M i ^ (2 * m + 1) * M j ^ (2 * m + 1))]
  · apply Finset.sum_congr rfl
    intro i _
    rw [← pow_mul, ← pow_add]
    ring_nf
  · intro i j hij
    have h1 : M i ^ (2 * m + 1) * M j = -(M j * M i ^ (2 * m + 1)) := anti_odd _ _ (hM i j hij) m
    have h2 : M j ^ (2 * m + 1) * M i ^ (2 * m + 1) = -(M i ^ (2 * m + 1) * M j ^ (2 * m + 1)) := by
      apply anti_odd
      rw [h1, neg_neg]
    rw [h2, add_neg_cancel]
