import OMAStatements.S_oeis_a034863
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a034863.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 6 := ⟨n - 6, by omega⟩
  have t1 : N + 6 - 1 = N + 5 := by omega
  have t2 : N + 6 - 2 = N + 4 := by omega
  have f6 : ((N + 6).factorial : ℚ) = ((N : ℚ) + 6) * ((N + 5).factorial : ℚ) := by
    rw [show N + 6 = (N + 5) + 1 from rfl, Nat.factorial_succ]
    push_cast
    ring
  have f5 : ((N + 5).factorial : ℚ) = ((N : ℚ) + 5) * ((N + 4).factorial : ℚ) := by
    rw [show N + 5 = (N + 4) + 1 from rfl, Nat.factorial_succ]
    push_cast
    ring
  simp only [t1, t2, OMA.S_oeis_a034863.a]
  rw [f6, f5]
  push_cast
  ring
