import OMAStatements.S_oeis_a299286
import Mathlib

open OMA.S_oeis_a299286 PowerSeries

namespace OMA.P

lemma H1 (v : ℕ → ℤ) (d m : ℕ) (h : m < d) : coeff m (X ^ d * mk v) = 0 := by
  rw [coeff_X_pow_mul', if_neg (by omega)]

lemma H3 (v : ℕ → ℤ) (d m k : ℕ) (h : m = k + d) : coeff m (X ^ d * mk v) = v k := by
  subst h
  rw [coeff_X_pow_mul, coeff_mk]

lemma c3' : (C (3 : ℤ) : ℤ⟦X⟧) = 3 := map_ofNat C 3
lemma c8' : (C (8 : ℤ) : ℤ⟦X⟧) = 8 := map_ofNat C 8
lemma c14' : (C (14 : ℤ) : ℤ⟦X⟧) = 14 := map_ofNat C 14
lemma c17' : (C (17 : ℤ) : ℤ⟦X⟧) = 17 := map_ofNat C 17

end OMA.P

open OMA.P

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a299286.main := by
  have e : mk a * ((1 - X) ^ 4 * (1 + X) * (1 + X ^ 2) : PowerSeries ℤ) = X ^ 0 * mk a - C 3 * (X ^ 1 * mk a) + C 3 * (X ^ 2 * mk a) - X ^ 3 * mk a - X ^ 4 * mk a + C 3 * (X ^ 5 * mk a) - C 3 * (X ^ 6 * mk a) + X ^ 7 * mk a := by
    rw [c3']
    all_goals ring
  have e' : (1 + 8 * X + 14 * X ^ 2 + 17 * X ^ 3 + 14 * X ^ 4 + 8 * X ^ 5 + X ^ 6 : PowerSeries ℤ) = X ^ 0 + C 8 * (X ^ 1) + C 14 * (X ^ 2) + C 17 * (X ^ 3) + C 14 * (X ^ 4) + C 8 * (X ^ 5) + X ^ 6 := by
    rw [c8', c14', c17']
    all_goals ring
  rw [e, e']
  have u0 : a 0 = 1 := by decide
  have u1 : a 1 = 11 := by decide
  have u2 : a 2 = 44 := by decide
  have u3 : a 3 = 117 := by decide
  have u4 : a 4 = 245 := by decide
  have u5 : a 5 = 444 := by decide
  have u6 : a 6 = 729 := by decide
  ext n
  simp only [map_add, map_sub, map_neg, coeff_C_mul, coeff_X_pow]
  rcases Nat.lt_or_ge n 7 with h | h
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
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    rw [H3 _ 0 (m + 7) (m + 7) rfl, H3 _ 1 (m + 7) (m + 6) rfl, H3 _ 2 (m + 7) (m + 5) rfl, H3 _ 3 (m + 7) (m + 4) rfl, H3 _ 4 (m + 7) (m + 3) rfl, H3 _ 5 (m + 7) (m + 2) rfl, H3 _ 6 (m + 7) (m + 1) rfl, H3 _ 7 (m + 7) (m + 0) rfl]
    simp only [show ¬ (m + 7 = 0) from by omega, show ¬ (m + 7 = 1) from by omega, show ¬ (m + 7 = 2) from by omega, show ¬ (m + 7 = 3) from by omega, show ¬ (m + 7 = 4) from by omega, show ¬ (m + 7 = 5) from by omega, show ¬ (m + 7 = 6) from by omega, if_false]
    have r : a (m + 7) = 3 * a (m + 6) - 3 * a (m + 5) + a (m + 4) + a (m + 3) - 3 * a (m + 2) + 3 * a (m + 1) - a (m + 0) := rfl
    linarith
