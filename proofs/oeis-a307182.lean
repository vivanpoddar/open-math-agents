import OMAStatements.S_oeis_a307182
import Mathlib

open OMA.S_oeis_a307182

theorem OMA.solution : type_of% @OMA.S_oeis_a307182.main := by
  intro n hn
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have ha : a (2 * m) = (m:ℤ) * (m - 2) * (m - 1) ^ 2 := by
      unfold a
      rw [pow_mul, neg_one_sq, one_pow]
      push_cast
      apply Int.ediv_eq_of_eq_mul_right (by norm_num)
      ring
    refine ⟨fun _ => ?_, fun h => ?_, ?_⟩
    · rw [ha]; push_cast
      symm; apply Int.ediv_eq_of_eq_mul_right (by norm_num); ring
    · exact absurd h (Nat.not_odd_iff_even.2 ⟨m, by ring⟩)
    · rw [ha]; unfold Z; push_cast
      have h1 : (2 * (m:ℤ) - 2) / 2 = m - 1 := by omega
      have h2 : (2 * (m:ℤ) - 2 - 1) / 2 = m - 2 := by omega
      have h3 : (2 * (m:ℤ)) / 2 = m := by omega
      have h4 : (2 * (m:ℤ) - 1) / 2 = m - 1 := by omega
      rw [h1, h2, h3, h4]; ring
  · have ha : a (2 * m + 1) = (m:ℤ) ^ 2 * (m - 1) ^ 2 := by
      unfold a
      rw [show (-1 : ℤ) ^ (2 * m + 1) = -1 from Odd.neg_one_pow ⟨m, rfl⟩]
      push_cast
      apply Int.ediv_eq_of_eq_mul_right (by norm_num)
      ring
    refine ⟨fun h => ?_, fun _ => ?_, ?_⟩
    · exact absurd h (Nat.not_even_iff_odd.2 ⟨m, by ring⟩)
    · rw [ha]; push_cast
      symm; apply Int.ediv_eq_of_eq_mul_right (by norm_num); ring
    · rw [ha]; unfold Z; push_cast
      have h1 : (2 * (m:ℤ) + 1 - 2) / 2 = m - 1 := by omega
      have h2 : (2 * (m:ℤ) + 1 - 2 - 1) / 2 = m - 1 := by omega
      have h3 : (2 * (m:ℤ) + 1) / 2 = m := by omega
      have h4 : (2 * (m:ℤ) + 1 - 1) / 2 = m := by omega
      rw [h1, h2, h3, h4]; ring
