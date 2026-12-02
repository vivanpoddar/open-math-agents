import OMAStatements.S_arxiv_2006_08171
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_08171.main := by
  intro E _ _ a z N hN
  have part1 : ∀ i ∈ Finset.Icc 1 N,
      ∑ j ∈ Finset.Icc 1 i, ∑ k ∈ Finset.Icc 1 j, a j k • z k =
        ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (i + 1 - n), a (n + k - 1) k • z k := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have h1 : ∀ j k : ℕ, j ∈ Finset.Icc 1 i ∧ k ∈ Finset.Icc 1 j ↔
        j ∈ Finset.Icc k i ∧ k ∈ Finset.Icc 1 i := by
      intro j k; simp only [Finset.mem_Icc]; omega
    have h2 : ∀ n k : ℕ, n ∈ Finset.Icc 1 N ∧ k ∈ Finset.Icc 1 (i + 1 - n) ↔
        n ∈ Finset.Icc 1 (i + 1 - k) ∧ k ∈ Finset.Icc 1 i := by
      intro n k; simp only [Finset.mem_Icc]; omega
    rw [Finset.sum_comm' h1, Finset.sum_comm' h2]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_Icc] at hk
    apply Finset.sum_nbij' (fun j => j + 1 - k) (fun n => n + k - 1)
    · intro j hj; simp only [Finset.mem_Icc, Finset.mem_coe] at hj ⊢; omega
    · intro n hn; simp only [Finset.mem_Icc, Finset.mem_coe] at hn ⊢; omega
    · intro j hj; simp only [Finset.mem_Icc, Finset.mem_coe] at hj; omega
    · intro n hn; simp only [Finset.mem_Icc, Finset.mem_coe] at hn; omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      rw [show j + 1 - k + k - 1 = j by omega]
  refine ⟨part1, ?_⟩
  apply Finset.sup_le
  intro i hi
  rw [part1 i hi]
  calc _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖∑ k ∈ Finset.Icc 1 (i + 1 - n), a (n + k - 1) k • z k‖₊ :=
        nnnorm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum (fun n _ =>
        Finset.le_sup (f := fun i => ‖∑ k ∈ Finset.Icc 1 (i + 1 - n), a (n + k - 1) k • z k‖₊) hi)
