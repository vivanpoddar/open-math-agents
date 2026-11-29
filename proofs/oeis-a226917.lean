import OMAStatements.S_oeis_a226917
import Mathlib

open OMA.S_oeis_a226917 PowerSeries

namespace OMA.P

lemma H1 (v : ℕ → ℤ) (d m : ℕ) (h : m < d) : coeff m (X ^ d * mk v) = 0 := by
  rw [coeff_X_pow_mul', if_neg (by omega)]

lemma H3 (v : ℕ → ℤ) (d m k : ℕ) (h : m = k + d) : coeff m (X ^ d * mk v) = v k := by
  subst h
  rw [coeff_X_pow_mul, coeff_mk]

lemma c2' : (C (2 : ℤ) : ℤ⟦X⟧) = 2 := map_ofNat C 2
lemma c4' : (C (4 : ℤ) : ℤ⟦X⟧) = 4 := map_ofNat C 4
lemma c5' : (C (5 : ℤ) : ℤ⟦X⟧) = 5 := map_ofNat C 5
lemma c8' : (C (8 : ℤ) : ℤ⟦X⟧) = 8 := map_ofNat C 8

end OMA.P

open OMA.P

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a226917.main := by
  have e : mk a * ((2 * X - 1) ^ 2 * (2 * X ^ 2 - 1) : PowerSeries ℤ) = -(X ^ 0 * mk a) + C 4 * (X ^ 1 * mk a) - C 2 * (X ^ 2 * mk a) - C 8 * (X ^ 3 * mk a) + C 8 * (X ^ 4 * mk a) := by
    rw [c2', c4', c8']
    all_goals ring
  have e' : (-(X ^ 2 * (5 * X ^ 3 - 5 * X ^ 2 + 1)) : PowerSeries ℤ) = -(X ^ 2) + C 5 * (X ^ 4) - C 5 * (X ^ 5) := by
    rw [c5']
    all_goals ring
  rw [e, e']
  have u0 : a 0 = 0 := by decide
  have u1 : a 1 = 0 := by decide
  have u2 : a 2 = 1 := by decide
  have u3 : a 3 = 4 := by decide
  have u4 : a 4 = 9 := by decide
  have u5 : a 5 = 25 := by decide
  ext n
  simp only [map_add, map_sub, map_neg, coeff_C_mul, coeff_X_pow]
  rcases Nat.lt_or_ge n 6 with h | h
  · interval_cases n
    · rw [H3 _ 0 0 0 rfl, H1 _ 1 0 (by norm_num), H1 _ 2 0 (by norm_num), H1 _ 3 0 (by norm_num), H1 _ 4 0 (by norm_num)]
      simp only [u0]
      norm_num
    · rw [H3 _ 0 1 1 rfl, H3 _ 1 1 0 rfl, H1 _ 2 1 (by norm_num), H1 _ 3 1 (by norm_num), H1 _ 4 1 (by norm_num)]
      simp only [u0, u1]
      norm_num
    · rw [H3 _ 0 2 2 rfl, H3 _ 1 2 1 rfl, H3 _ 2 2 0 rfl, H1 _ 3 2 (by norm_num), H1 _ 4 2 (by norm_num)]
      simp only [u0, u1, u2]
      norm_num
    · rw [H3 _ 0 3 3 rfl, H3 _ 1 3 2 rfl, H3 _ 2 3 1 rfl, H3 _ 3 3 0 rfl, H1 _ 4 3 (by norm_num)]
      simp only [u0, u1, u2, u3]
      norm_num
    · rw [H3 _ 0 4 4 rfl, H3 _ 1 4 3 rfl, H3 _ 2 4 2 rfl, H3 _ 3 4 1 rfl, H3 _ 4 4 0 rfl]
      simp only [u0, u1, u2, u3, u4]
      norm_num
    · rw [H3 _ 0 5 5 rfl, H3 _ 1 5 4 rfl, H3 _ 2 5 3 rfl, H3 _ 3 5 2 rfl, H3 _ 4 5 1 rfl]
      simp only [u0, u1, u2, u3, u4, u5]
      norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    rw [H3 _ 0 (m + 6) (m + 6) rfl, H3 _ 1 (m + 6) (m + 5) rfl, H3 _ 2 (m + 6) (m + 4) rfl, H3 _ 3 (m + 6) (m + 3) rfl, H3 _ 4 (m + 6) (m + 2) rfl]
    simp only [show ¬ (m + 6 = 2) from by omega, show ¬ (m + 6 = 4) from by omega, show ¬ (m + 6 = 5) from by omega, if_false]
    have r : a (m + 6) = 4 * a (m + 5) - 2 * a (m + 4) - 8 * a (m + 3) + 8 * a (m + 2) := rfl
    linarith
