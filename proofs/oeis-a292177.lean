import OMAStatements.S_oeis_a292177
import Mathlib

open OMA.S_oeis_a292177

theorem OMA.solution : type_of% @OMA.S_oeis_a292177.main := by
  intro p hp hodd
  have h3 : 3 ≤ p := by
    have := hp.two_le
    rcases hodd with ⟨c, rfl⟩
    omega
  unfold coefficient
  rw [Nat.Prime.divisors hp, Finset.sum_pair (by omega : (1 : ℕ) ≠ p)]
  have e1 : positiveCoefficient 1 (p / 1) = 0 := by
    unfold positiveCoefficient
    rw [Nat.div_one, if_pos (by omega)]
    have h0 : Nat.choose 0 (p - 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h0]
  have e2 : negativeCoefficient 1 (p / 1) = 0 := by
    unfold negativeCoefficient
    simp
  have e3 : positiveCoefficient p (p / p) = 0 := by
    unfold positiveCoefficient
    rw [Nat.div_self hp.pos, if_neg (by omega)]
  have e4 : negativeCoefficient p (p / p) = 0 := by
    unfold negativeCoefficient
    rw [Nat.div_self hp.pos, if_neg (by omega)]
  rw [e1, e2, e3, e4]
  norm_num
