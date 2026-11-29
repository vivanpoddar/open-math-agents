import OMAStatements.S_oeis_a104934
import Mathlib

open OMA.S_oeis_a104934

namespace OMA.P

lemma P : ∀ m : ℕ, 2 * a (m + 1) = b (m + 1) + c m ∧ 2 * a (m + 2) = b (m + 2) + c (m + 1) := by
  intro m
  induction m with
  | zero => exact ⟨by decide, by decide⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨h2, ?_⟩
    have ea : a (m + 3) = 3 * a (m + 2) + 2 * a (m + 1) := rfl
    have eb : b (m + 3) = 3 * b (m + 2) + 2 * b (m + 1) := rfl
    have ec : c (m + 2) = 3 * c (m + 1) + 2 * c m := rfl
    show 2 * a (m + 3) = b (m + 3) + c (m + 2)
    omega

end OMA.P

theorem OMA.solution : type_of% @OMA.S_oeis_a104934.main := by
  refine ⟨by decide, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show m + 1 - 1 = m from by omega]
  exact (OMA.P.P m).1
