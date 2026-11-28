import OMAStatements.S_oeis_a286282
import Mathlib

open OMA.S_oeis_a286282

namespace OMA.P286282

lemma bs (n : ℕ) : b (n + 1) = ((n : ℤ) + 1) * b n + 1 := rfl

lemma av (n : ℕ) : a (n + 1) = 2 * b n - ((n : ℤ) - 1) := by
  unfold a
  rw [Nat.add_sub_cancel]
  push_cast
  ring

end OMA.P286282

theorem OMA.solution : type_of% @OMA.S_oeis_a286282.main := by
  constructor
  · intro n hn
    obtain ⟨N, rfl⟩ : ∃ N, n = N + 5 := ⟨n - 5, by omega⟩
    have t1 : N + 5 - 1 = N + 4 := by omega
    have t2 : N + 5 - 2 = N + 3 := by omega
    have t3 : N + 5 - 3 = N + 2 := by omega
    have t4 : N + 5 - 4 = N + 1 := by omega
    rw [t1, t2, t3, t4, OMA.P286282.av (N + 4), OMA.P286282.av (N + 3), OMA.P286282.av (N + 2),
      OMA.P286282.av (N + 1), OMA.P286282.av N, OMA.P286282.bs (N + 3), OMA.P286282.bs (N + 2),
      OMA.P286282.bs (N + 1), OMA.P286282.bs N]
    push_cast
    ring
  · intro n hn
    obtain ⟨N, rfl⟩ : ∃ N, n = N + 4 := ⟨n - 4, by omega⟩
    have t1 : N + 4 - 1 = N + 3 := by omega
    have t2 : N + 4 - 2 = N + 2 := by omega
    have t3 : N + 4 - 3 = N + 1 := by omega
    rw [t1, t2, t3, OMA.P286282.av (N + 3), OMA.P286282.av (N + 2), OMA.P286282.av (N + 1),
      OMA.P286282.av N, OMA.P286282.bs (N + 2), OMA.P286282.bs (N + 1), OMA.P286282.bs N]
    push_cast
    ring
