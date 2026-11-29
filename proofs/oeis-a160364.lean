import OMAStatements.S_oeis_a160364
import Mathlib

open OMA.S_oeis_a160364

theorem OMA.solution : type_of% @OMA.S_oeis_a160364.main := by
  intro h
  have key : ∀ s n : ℕ, weight n + cosets n ≤ s → ∃ k : ℕ, step^[k] n = 0 := by
    intro s
    induction s with
    | zero =>
      intro n hn
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact ⟨0, rfl⟩
      · obtain ⟨k, hk⟩ := h n hpos
        rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    | succ s ih =>
      intro n hn
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact ⟨0, rfl⟩
      · obtain ⟨k, hk⟩ := h n hpos
        have hlt : weight (step^[k] n) + cosets (step^[k] n) ≤ s := by
          rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        obtain ⟨k', hk'⟩ := ih _ hlt
        exact ⟨k' + k, by rw [Function.iterate_add_apply]; exact hk'⟩
  intro n
  exact key _ n le_rfl
