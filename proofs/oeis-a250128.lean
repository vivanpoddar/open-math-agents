import OMAStatements.S_oeis_a250128
import Mathlib

open OMA.S_oeis_a250128

namespace OMA.P

lemma ha (n : ℕ) : a (n + 1) = firstRow (n + 1) + 3 * weightedRows (history n).tail := rfl

lemma ht (n : ℕ) : (history (n + 1)).tail = history n := rfl

lemma hw (n : ℕ) : weightedRows (history (n + 1)) = a (n + 1) + 3 * geometricSum (history n) := rfl

lemma hg (n : ℕ) : geometricSum (history (n + 1)) = a (n + 1) + 2 * geometricSum (history n) := rfl

end OMA.P

open OMA.P

theorem OMA.solution : type_of% @OMA.S_oeis_a250128.main := by
  intro n
  rcases n with _ | k
  · decide
  · have e3 : a (k + 3) = firstRow (k + 3) + 3 * weightedRows (history (k + 2)).tail := ha (k + 2)
    have ht1 : (history (k + 2)).tail = history (k + 1) := ht (k + 1)
    rw [ht1, hw k] at e3
    have e4 : a (k + 4) = firstRow (k + 4) + 3 * weightedRows (history (k + 3)).tail := ha (k + 3)
    have hw1 : weightedRows (history (k + 2)) = a (k + 2) + 3 * geometricSum (history (k + 1)) :=
      hw (k + 1)
    have ht2 : (history (k + 3)).tail = history (k + 2) := ht (k + 2)
    rw [ht2, hw1, hg k] at e4
    have ef : firstRow (k + 4) = 2 * firstRow (k + 3) := rfl
    show a (k + 4) = 2 * a (k + 3) + 3 * a (k + 2) + 3 * a (k + 1)
    omega
