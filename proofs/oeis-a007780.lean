import OMAStatements.S_oeis_a007780
import Mathlib

open OMA.S_oeis_a007780 PowerSeries

namespace OMA.P

lemma H1 (v : ℕ → ℤ) (d m : ℕ) (h : m < d) : coeff m (X ^ d * mk v) = 0 := by
  rw [coeff_X_pow_mul', if_neg (by omega)]

lemma H3 (v : ℕ → ℤ) (d m k : ℕ) (h : m = k + d) : coeff m (X ^ d * mk v) = v k := by
  subst h
  rw [coeff_X_pow_mul, coeff_mk]

lemma c2' : (C (2 : ℤ) : ℤ⟦X⟧) = 2 := map_ofNat C 2
lemma c3' : (C (3 : ℤ) : ℤ⟦X⟧) = 3 := map_ofNat C 3
lemma c7' : (C (7 : ℤ) : ℤ⟦X⟧) = 7 := map_ofNat C 7
lemma c9' : (C (9 : ℤ) : ℤ⟦X⟧) = 9 := map_ofNat C 9
lemma c13' : (C (13 : ℤ) : ℤ⟦X⟧) = 13 := map_ofNat C 13
lemma c18' : (C (18 : ℤ) : ℤ⟦X⟧) = 18 := map_ofNat C 18
lemma c27' : (C (27 : ℤ) : ℤ⟦X⟧) = 27 := map_ofNat C 27
lemma c30' : (C (30 : ℤ) : ℤ⟦X⟧) = 30 := map_ofNat C 30
lemma c75' : (C (75 : ℤ) : ℤ⟦X⟧) = 75 := map_ofNat C 75
lemma c243' : (C (243 : ℤ) : ℤ⟦X⟧) = 243 := map_ofNat C 243

end OMA.P

open OMA.P

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a007780.main := by
  have e : mk a * (1 - 3 * X ^ 2 : PowerSeries ℤ) = X ^ 0 * mk a - C 3 * (X ^ 2 * mk a) := by
    rw [c3']
    all_goals ring
  have e' : (X * (1 + 2 * X - 7 * X ^ 5 - 9 * X ^ 6 - 13 * X ^ 7 - 27 * X ^ 8 - 30 * X ^ 9 - 27 * X ^ 10 - 9 * X ^ 11 - 75 * X ^ 13 - 243 * X ^ 14 - 18 * X ^ 15) : PowerSeries ℤ) = X ^ 1 + C 2 * (X ^ 2) - C 7 * (X ^ 6) - C 9 * (X ^ 7) - C 13 * (X ^ 8) - C 27 * (X ^ 9) - C 30 * (X ^ 10) - C 27 * (X ^ 11) - C 9 * (X ^ 12) - C 75 * (X ^ 14) - C 243 * (X ^ 15) - C 18 * (X ^ 16) := by
    rw [c2', c7', c9', c13', c18', c27', c30', c75', c243']
    all_goals ring
  rw [e, e']
  have u0 : a 0 = 0 := by decide
  have u1 : a 1 = 1 := by decide
  have u2 : a 2 = 2 := by decide
  have u3 : a 3 = 3 := by decide
  have u4 : a 4 = 6 := by decide
  have u5 : a 5 = 9 := by decide
  have u6 : a 6 = 11 := by decide
  have u7 : a 7 = 18 := by decide
  have u8 : a 8 = 20 := by decide
  have u9 : a 9 = 27 := by decide
  have u10 : a 10 = 30 := by decide
  have u11 : a 11 = 54 := by decide
  have u12 : a 12 = 81 := by decide
  have u13 : a 13 = 162 := by decide
  have u14 : a 14 = 168 := by decide
  have u15 : a 15 = 243 := by decide
  have u16 : a 16 = 486 := by decide
  ext n
  simp only [map_add, map_sub, map_neg, coeff_C_mul, coeff_X_pow]
  rcases Nat.lt_or_ge n 17 with h | h
  · interval_cases n
    · rw [H3 _ 0 0 0 rfl, H1 _ 2 0 (by norm_num)]
      simp only [u0]
      norm_num
    · rw [H3 _ 0 1 1 rfl, H1 _ 2 1 (by norm_num)]
      simp only [u0, u1]
      norm_num
    · rw [H3 _ 0 2 2 rfl, H3 _ 2 2 0 rfl]
      simp only [u0, u1, u2]
      norm_num
    · rw [H3 _ 0 3 3 rfl, H3 _ 2 3 1 rfl]
      simp only [u0, u1, u2, u3]
      norm_num
    · rw [H3 _ 0 4 4 rfl, H3 _ 2 4 2 rfl]
      simp only [u0, u1, u2, u3, u4]
      norm_num
    · rw [H3 _ 0 5 5 rfl, H3 _ 2 5 3 rfl]
      simp only [u0, u1, u2, u3, u4, u5]
      norm_num
    · rw [H3 _ 0 6 6 rfl, H3 _ 2 6 4 rfl]
      simp only [u0, u1, u2, u3, u4, u5, u6]
      norm_num
    · rw [H3 _ 0 7 7 rfl, H3 _ 2 7 5 rfl]
      simp only [u0, u1, u2, u3, u4, u5, u6, u7]
      norm_num
    · rw [H3 _ 0 8 8 rfl, H3 _ 2 8 6 rfl]
      simp only [u0, u1, u2, u3, u4, u5, u6, u7, u8]
      norm_num
    · rw [H3 _ 0 9 9 rfl, H3 _ 2 9 7 rfl]
      simp only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9]
      norm_num
    · rw [H3 _ 0 10 10 rfl, H3 _ 2 10 8 rfl]
      simp only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10]
      norm_num
    · rw [H3 _ 0 11 11 rfl, H3 _ 2 11 9 rfl]
      simp only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11]
      norm_num
    · rw [H3 _ 0 12 12 rfl, H3 _ 2 12 10 rfl]
      simp only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12]
      norm_num
    · rw [H3 _ 0 13 13 rfl, H3 _ 2 13 11 rfl]
      simp only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13]
      norm_num
    · rw [H3 _ 0 14 14 rfl, H3 _ 2 14 12 rfl]
      simp only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]
      norm_num
    · rw [H3 _ 0 15 15 rfl, H3 _ 2 15 13 rfl]
      simp only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]
      norm_num
    · rw [H3 _ 0 16 16 rfl, H3 _ 2 16 14 rfl]
      simp only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16]
      norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 17 := ⟨n - 17, by omega⟩
    rw [H3 _ 0 (m + 17) (m + 17) rfl, H3 _ 2 (m + 17) (m + 15) rfl]
    simp only [show ¬ (m + 17 = 1) from by omega, show ¬ (m + 17 = 2) from by omega, show ¬ (m + 17 = 6) from by omega, show ¬ (m + 17 = 7) from by omega, show ¬ (m + 17 = 8) from by omega, show ¬ (m + 17 = 9) from by omega, show ¬ (m + 17 = 10) from by omega, show ¬ (m + 17 = 11) from by omega, show ¬ (m + 17 = 12) from by omega, show ¬ (m + 17 = 14) from by omega, show ¬ (m + 17 = 15) from by omega, show ¬ (m + 17 = 16) from by omega, if_false]
    have r : a (m + 17) = 3 * a (m + 15) := rfl
    linarith
