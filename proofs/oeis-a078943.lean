import OMAStatements.S_oeis_a078943
import Mathlib

open OMA.S_oeis_a078943 in
theorem OMA.solution : type_of% @OMA.S_oeis_a078943.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  show (L (k + 1)).headD 0 = (L k).headD 0 + (k + 1) ∨
    (L (k + 1)).headD 0 + (k + 1) = (L k).headD 0
  simp only [L, List.headD_cons]
  split_ifs with h
  · right
    have := h.1
    omega
  · left
    rfl
