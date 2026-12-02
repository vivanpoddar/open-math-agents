import OMAStatements.S_arxiv_2110_14740
import Mathlib

namespace OMA.P_arxiv_2110_14740
open OMA.S_arxiv_2110_14740

theorem hVH (K : Type) [Field K] (ℓ : ℕ) : V K ℓ * H K ℓ = Jb K ℓ := by
  ext i j
  simp only [Matrix.mul_apply, V, H, Jb, Matrix.of_apply]
  rw [Finset.sum_eq_single (Fin.castSucc j)]
  · simp [Fin.coe_castSucc]
  · intro k _ hk
    have : (k : ℕ) ≠ (j : ℕ) := fun h => hk (Fin.ext (by simp [h]))
    simp [this]
  · simp

theorem hHV (K : Type) [Field K] (ℓ : ℕ) : H K ℓ * V K ℓ = Jb K (ℓ + 1) := by
  ext i j
  simp only [Matrix.mul_apply, V, H, Jb, Matrix.of_apply]
  by_cases hi : (i : ℕ) < ℓ
  · rw [Finset.sum_eq_single ⟨i, hi⟩]
    · simp
    · intro k _ hk
      have : (i : ℕ) ≠ (k : ℕ) := fun h => hk (Fin.ext (by simp [h]))
      simp [this]
    · simp
  · rw [Finset.sum_eq_zero]
    · have : (j : ℕ) ≠ (i : ℕ) + 1 := by have := j.isLt; omega
      simp [this]
    · intro k _
      have : (i : ℕ) ≠ (k : ℕ) := by have := k.isLt; omega
      simp [this]

end OMA.P_arxiv_2110_14740

open OMA.S_arxiv_2110_14740 OMA.P_arxiv_2110_14740 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2110_14740.main := by
  intro K _ ℓ
  have h1 := hHV K ℓ
  have h2 := hVH K ℓ
  refine ⟨⟨h1, h2⟩, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc, h1, h2] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Matrix.mul_one, Matrix.one_mul, ← Matrix.mul_assoc, h1, h2]
