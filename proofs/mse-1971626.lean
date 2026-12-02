import OMAStatements.S_mse_1971626
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1971626.main := by
  intro n hn huniq
  by_contra h
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨m, rfl⟩ := he
    have hmo : Odd m := by
      rcases Nat.even_or_odd m with hme | hmo
      · exfalso; obtain ⟨r, rfl⟩ := hme; exact h ⟨r, by ring⟩
      · exact hmo
    have ht : Nat.totient m = Nat.totient (m + m) := by
      rw [← two_mul, Nat.totient_mul (Nat.coprime_two_left.mpr hmo), Nat.totient_two, one_mul]
    have := huniq m ht
    omega
  · have ht : Nat.totient (2 * n) = Nat.totient n := by
      rw [Nat.totient_mul (Nat.coprime_two_left.mpr ho), Nat.totient_two, one_mul]
    have := huniq (2 * n) ht
    omega
