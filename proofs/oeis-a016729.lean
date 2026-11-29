import OMAStatements.S_oeis_a016729
import Mathlib

open OMA.S_oeis_a016729 PowerSeries

namespace OMA.P

lemma H1 (v : ℕ → ℤ) (d m : ℕ) (h : m < d) : coeff m (X ^ d * mk v) = 0 := by
  rw [coeff_X_pow_mul', if_neg (by omega)]

lemma H3 (v : ℕ → ℤ) (d m k : ℕ) (h : m = k + d) : coeff m (X ^ d * mk v) = v k := by
  subst h
  rw [coeff_X_pow_mul, coeff_mk]

lemma c2' : (C (2 : ℤ) : ℤ⟦X⟧) = 2 := map_ofNat C 2

end OMA.P

open OMA.P

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a016729.main := by
  have e : mk a * (X ^ 7 - X ^ 6 - X + 1 : PowerSeries ℤ) = X ^ 0 * mk a - X ^ 1 * mk a - X ^ 6 * mk a + X ^ 7 * mk a := by
    all_goals ring
  have e' : (X * (-2 * X ^ 6 + X ^ 5 + X ^ 4 + X + 1) : PowerSeries ℤ) = X ^ 1 + X ^ 2 + X ^ 5 + X ^ 6 - C 2 * (X ^ 7) := by
    rw [c2']
    all_goals ring
  rw [e, e']
  have u0 : a 0 = 0 := by decide
  have u1 : a 1 = 1 := by decide
  have u2 : a 2 = 2 := by decide
  have u3 : a 3 = 2 := by decide
  have u4 : a 4 = 2 := by decide
  have u5 : a 5 = 3 := by decide
  have u6 : a 6 = 4 := by decide
  have u7 : a 7 = 3 := by decide
  ext n
  simp only [map_add, map_sub, map_neg, coeff_C_mul, coeff_X_pow]
  rcases Nat.lt_or_ge n 8 with h | h
  · interval_cases n
    · rw [H3 _ 0 0 0 rfl, H1 _ 1 0 (by norm_num), H1 _ 6 0 (by norm_num), H1 _ 7 0 (by norm_num)]
      simp only [u0]
      norm_num
    · rw [H3 _ 0 1 1 rfl, H3 _ 1 1 0 rfl, H1 _ 6 1 (by norm_num), H1 _ 7 1 (by norm_num)]
      simp only [u0, u1]
      norm_num
    · rw [H3 _ 0 2 2 rfl, H3 _ 1 2 1 rfl, H1 _ 6 2 (by norm_num), H1 _ 7 2 (by norm_num)]
      simp only [u0, u1, u2]
      norm_num
    · rw [H3 _ 0 3 3 rfl, H3 _ 1 3 2 rfl, H1 _ 6 3 (by norm_num), H1 _ 7 3 (by norm_num)]
      simp only [u0, u1, u2, u3]
      norm_num
    · rw [H3 _ 0 4 4 rfl, H3 _ 1 4 3 rfl, H1 _ 6 4 (by norm_num), H1 _ 7 4 (by norm_num)]
      simp only [u0, u1, u2, u3, u4]
      norm_num
    · rw [H3 _ 0 5 5 rfl, H3 _ 1 5 4 rfl, H1 _ 6 5 (by norm_num), H1 _ 7 5 (by norm_num)]
      simp only [u0, u1, u2, u3, u4, u5]
      norm_num
    · rw [H3 _ 0 6 6 rfl, H3 _ 1 6 5 rfl, H3 _ 6 6 0 rfl, H1 _ 7 6 (by norm_num)]
      simp only [u0, u1, u2, u3, u4, u5, u6]
      norm_num
    · rw [H3 _ 0 7 7 rfl, H3 _ 1 7 6 rfl, H3 _ 6 7 1 rfl, H3 _ 7 7 0 rfl]
      simp only [u0, u1, u2, u3, u4, u5, u6, u7]
      norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    rw [H3 _ 0 (m + 8) (m + 8) rfl, H3 _ 1 (m + 8) (m + 7) rfl, H3 _ 6 (m + 8) (m + 2) rfl, H3 _ 7 (m + 8) (m + 1) rfl]
    simp only [show ¬ (m + 8 = 1) from by omega, show ¬ (m + 8 = 2) from by omega, show ¬ (m + 8 = 5) from by omega, show ¬ (m + 8 = 6) from by omega, show ¬ (m + 8 = 7) from by omega, if_false]
    have r : a (m + 8) = a (m + 7) + a (m + 2) - a (m + 1) := rfl
    linarith
