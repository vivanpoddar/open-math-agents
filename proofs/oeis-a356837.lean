import OMAStatements.S_oeis_a356837
import Mathlib

open OMA.S_oeis_a356837 PowerSeries

namespace OMA.P

lemma H1 (v : ℕ → ℤ) (d m : ℕ) (h : m < d) : coeff m (X ^ d * mk v) = 0 := by
  rw [coeff_X_pow_mul', if_neg (by omega)]

lemma H3 (v : ℕ → ℤ) (d m k : ℕ) (h : m = k + d) : coeff m (X ^ d * mk v) = v k := by
  subst h
  rw [coeff_X_pow_mul, coeff_mk]

lemma c7' : (C (7 : ℤ) : ℤ⟦X⟧) = 7 := map_ofNat C 7
lemma c11' : (C (11 : ℤ) : ℤ⟦X⟧) = 11 := map_ofNat C 11
lemma c13' : (C (13 : ℤ) : ℤ⟦X⟧) = 13 := map_ofNat C 13
lemma c23' : (C (23 : ℤ) : ℤ⟦X⟧) = 23 := map_ofNat C 23
lemma c29' : (C (29 : ℤ) : ℤ⟦X⟧) = 29 := map_ofNat C 29

end OMA.P

open OMA.P

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a356837.main := by
  have e : mk a * ((X - 1) * (-X ^ 6 + 12 * X ^ 5 + X ^ 4 + 30 * X ^ 3 + X ^ 2 + 12 * X - 1) : PowerSeries ℤ) = X ^ 0 * mk a - C 13 * (X ^ 1 * mk a) + C 11 * (X ^ 2 * mk a) - C 29 * (X ^ 3 * mk a) + C 29 * (X ^ 4 * mk a) - C 11 * (X ^ 5 * mk a) + C 13 * (X ^ 6 * mk a) - X ^ 7 * mk a := by
    rw [c11', c13', c29']
    all_goals ring
  have e' : ((X + 1) * (X ^ 6 + 6 * X ^ 5 + 5 * X ^ 4 + 18 * X ^ 3 + 5 * X ^ 2 + 6 * X + 1) : PowerSeries ℤ) = X ^ 0 + C 7 * (X ^ 1) + C 11 * (X ^ 2) + C 23 * (X ^ 3) + C 23 * (X ^ 4) + C 11 * (X ^ 5) + C 7 * (X ^ 6) + X ^ 7 := by
    rw [c7', c11', c23']
    all_goals ring
  rw [e, e']
  have u0 : a 0 = 1 := by decide
  have u1 : a 1 = 20 := by decide
  have u2 : a 2 = 260 := by decide
  have u3 : a 3 = 3212 := by decide
  have u4 : a 4 = 39470 := by decide
  have u5 : a 5 = 484760 := by decide
  have u6 : a 6 = 5953532 := by decide
  have u7 : a 7 = 73117640 := by decide
  ext n
  simp only [map_add, map_sub, map_neg, coeff_C_mul, coeff_X_pow]
  rcases Nat.lt_or_ge n 8 with h | h
  · interval_cases n
    · rw [H3 _ 0 0 0 rfl, H1 _ 1 0 (by norm_num), H1 _ 2 0 (by norm_num), H1 _ 3 0 (by norm_num), H1 _ 4 0 (by norm_num), H1 _ 5 0 (by norm_num), H1 _ 6 0 (by norm_num), H1 _ 7 0 (by norm_num)]
      simp only [u0]
      norm_num
    · rw [H3 _ 0 1 1 rfl, H3 _ 1 1 0 rfl, H1 _ 2 1 (by norm_num), H1 _ 3 1 (by norm_num), H1 _ 4 1 (by norm_num), H1 _ 5 1 (by norm_num), H1 _ 6 1 (by norm_num), H1 _ 7 1 (by norm_num)]
      simp only [u0, u1]
      norm_num
    · rw [H3 _ 0 2 2 rfl, H3 _ 1 2 1 rfl, H3 _ 2 2 0 rfl, H1 _ 3 2 (by norm_num), H1 _ 4 2 (by norm_num), H1 _ 5 2 (by norm_num), H1 _ 6 2 (by norm_num), H1 _ 7 2 (by norm_num)]
      simp only [u0, u1, u2]
      norm_num
    · rw [H3 _ 0 3 3 rfl, H3 _ 1 3 2 rfl, H3 _ 2 3 1 rfl, H3 _ 3 3 0 rfl, H1 _ 4 3 (by norm_num), H1 _ 5 3 (by norm_num), H1 _ 6 3 (by norm_num), H1 _ 7 3 (by norm_num)]
      simp only [u0, u1, u2, u3]
      norm_num
    · rw [H3 _ 0 4 4 rfl, H3 _ 1 4 3 rfl, H3 _ 2 4 2 rfl, H3 _ 3 4 1 rfl, H3 _ 4 4 0 rfl, H1 _ 5 4 (by norm_num), H1 _ 6 4 (by norm_num), H1 _ 7 4 (by norm_num)]
      simp only [u0, u1, u2, u3, u4]
      norm_num
    · rw [H3 _ 0 5 5 rfl, H3 _ 1 5 4 rfl, H3 _ 2 5 3 rfl, H3 _ 3 5 2 rfl, H3 _ 4 5 1 rfl, H3 _ 5 5 0 rfl, H1 _ 6 5 (by norm_num), H1 _ 7 5 (by norm_num)]
      simp only [u0, u1, u2, u3, u4, u5]
      norm_num
    · rw [H3 _ 0 6 6 rfl, H3 _ 1 6 5 rfl, H3 _ 2 6 4 rfl, H3 _ 3 6 3 rfl, H3 _ 4 6 2 rfl, H3 _ 5 6 1 rfl, H3 _ 6 6 0 rfl, H1 _ 7 6 (by norm_num)]
      simp only [u0, u1, u2, u3, u4, u5, u6]
      norm_num
    · rw [H3 _ 0 7 7 rfl, H3 _ 1 7 6 rfl, H3 _ 2 7 5 rfl, H3 _ 3 7 4 rfl, H3 _ 4 7 3 rfl, H3 _ 5 7 2 rfl, H3 _ 6 7 1 rfl, H3 _ 7 7 0 rfl]
      simp only [u0, u1, u2, u3, u4, u5, u6, u7]
      norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    rw [H3 _ 0 (m + 8) (m + 8) rfl, H3 _ 1 (m + 8) (m + 7) rfl, H3 _ 2 (m + 8) (m + 6) rfl, H3 _ 3 (m + 8) (m + 5) rfl, H3 _ 4 (m + 8) (m + 4) rfl, H3 _ 5 (m + 8) (m + 3) rfl, H3 _ 6 (m + 8) (m + 2) rfl, H3 _ 7 (m + 8) (m + 1) rfl]
    simp only [show ¬ (m + 8 = 0) from by omega, show ¬ (m + 8 = 1) from by omega, show ¬ (m + 8 = 2) from by omega, show ¬ (m + 8 = 3) from by omega, show ¬ (m + 8 = 4) from by omega, show ¬ (m + 8 = 5) from by omega, show ¬ (m + 8 = 6) from by omega, show ¬ (m + 8 = 7) from by omega, if_false]
    have r : a (m + 8) = 13 * a (m + 7) - 11 * a (m + 6) + 29 * a (m + 5) - 29 * a (m + 4) + 11 * a (m + 3) - 13 * a (m + 2) + a (m + 1) := rfl
    linarith
