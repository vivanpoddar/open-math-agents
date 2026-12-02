import OMAStatements.S_oeis_a261931
import Mathlib

namespace OMA.P_oeis_a261931
open OMA.S_oeis_a261931

theorem len (k : ℕ) : (build k).length = 2 * k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [build, step, List.length_append, List.length_singleton, ih]
    ring

end OMA.P_oeis_a261931

open OMA.S_oeis_a261931 in
theorem OMA.solution : type_of% @OMA.S_oeis_a261931.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold a261931
  rw [show 2 * (m + 1) / 2 = m + 1 by omega, build, step]
  simp only [List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_right (by rw [OMA.P_oeis_a261931.len]; omega)]
  simp only [OMA.P_oeis_a261931.len]
  rw [show 2 * (m + 1) - (2 * m + 2) = 0 by omega]
  rfl
