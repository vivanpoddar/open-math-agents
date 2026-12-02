import OMAStatements.S_arxiv_2306_09230
import Mathlib

open OMA.S_arxiv_2306_09230 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_09230.main := by
  have hz : ∀ (h : ℚ) (k i : ℕ), 1 ≤ i → i ≤ k →
      ((((i : ℕ) : ℚ) - 1) * (1 - (-6 / h)) - 4) * ((((i : ℕ) : ℚ) - 2) * (1 - (-6 / h)) - 5) *
        ((((i : ℕ) : ℚ) - 2) * (1 - (-6 / h)) - 6) = 0 → dimYstar h k = 0 := by
    intro h k i hi hik h0
    unfold dimYstar dimY
    rw [Finset.prod_eq_zero (i := i) (Finset.mem_Icc.mpr ⟨hi, hik⟩) (by rw [h0, zero_div])]
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · intro k hk
    refine ⟨hz 9 k 5 (by norm_num) (by omega) (by norm_num),
      hz 12 k 6 (by norm_num) (by omega) (by norm_num),
      hz 18 k 4 (by norm_num) (by omega) (by norm_num),
      hz 24 k 6 (by norm_num) (by omega) (by norm_num),
      hz 30 k 7 (by norm_num) (by omega) (by norm_num)⟩
  · decide +kernel
  · decide +kernel
