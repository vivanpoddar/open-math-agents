import OMAStatements.S_mse_5011086
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_5011086.main := by
  intro n hn
  have h4 : ∀ j : ℕ, 4 ^ j % 3 = 1 := fun j => by rw [Nat.pow_mod]; norm_num
  have h24 : ∀ j : ℕ, 2 ^ (2 * j) = 4 ^ j := fun j => by rw [pow_mul]; norm_num
  have h4pos : ∀ j : ℕ, 1 ≤ 4 ^ j := fun j => Nat.one_le_pow _ _ (by norm_num)
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · rw [h24] at hk
      refine ⟨j, ?_, ?_⟩
      · by_contra hj
        have : 4 ^ j ≤ 4 := by
          calc 4 ^ j ≤ 4 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
            _ = 4 := by norm_num
        omega
      · have := h4 j
        omega
    · exfalso
      rw [pow_succ, h24] at hk
      have := h4 j
      omega
  · rintro ⟨j, hj, rfl⟩
    refine ⟨2 * j, ?_⟩
    rw [h24]
    have := h4 j
    have := h4pos j
    omega
