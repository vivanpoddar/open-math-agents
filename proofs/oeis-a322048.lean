import OMAStatements.S_oeis_a322048
import Mathlib

open OMA.S_oeis_a322048 PowerSeries

namespace OMA.P

lemma H1 (v : ℕ → ℤ) (d m : ℕ) (h : m < d) : coeff m (X ^ d * mk v) = 0 := by
  rw [coeff_X_pow_mul', if_neg (by omega)]

lemma H3 (v : ℕ → ℤ) (d m k : ℕ) (h : m = k + d) : coeff m (X ^ d * mk v) = v k := by
  subst h
  rw [coeff_X_pow_mul, coeff_mk]

lemma c2' : (C (2 : ℤ) : ℤ⟦X⟧) = 2 := map_ofNat C 2
lemma c3' : (C (3 : ℤ) : ℤ⟦X⟧) = 3 := map_ofNat C 3
lemma c6' : (C (6 : ℤ) : ℤ⟦X⟧) = 6 := map_ofNat C 6

end OMA.P

open OMA.P

theorem OMA.solution : type_of% @OMA.S_oeis_a322048.main := by
  have e : mk a * ((1 - X) * (1 - 2 * X) : PowerSeries ℤ) =
      mk a - C 3 * (X ^ 1 * mk a) + C 2 * (X ^ 2 * mk a) := by
    rw [c3', c2']
    ring
  have e' : (X * (6 * X ^ 4 + 2 * X ^ 2 + 2 * X + 1) : PowerSeries ℤ) =
      C 6 * X ^ 5 + C 2 * X ^ 3 + C 2 * X ^ 2 + X ^ 1 := by
    rw [c6', c2']
    ring
  rw [e, e']
  have u0 : a 0 = 0 := rfl
  have u1 : a 1 = 1 := rfl
  have u2 : a 2 = 5 := rfl
  have u3 : a 3 = 15 := rfl
  have u4 : a 4 = 35 := rfl
  have u5 : a 5 = 81 := by decide
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mk, coeff_X_pow]
  rcases Nat.lt_or_ge n 6 with h | h
  · interval_cases n
    · rw [H1 _ 1 0 (by norm_num), H1 _ 2 0 (by norm_num)]
      simp only [u0]
      norm_num
    · rw [H3 _ 1 1 0 rfl, H1 _ 2 1 (by norm_num)]
      simp only [u0, u1]
      norm_num
    · rw [H3 _ 1 2 1 rfl, H3 _ 2 2 0 rfl]
      simp only [u0, u1, u2]
      norm_num
    · rw [H3 _ 1 3 2 rfl, H3 _ 2 3 1 rfl]
      simp only [u1, u2, u3]
      norm_num
    · rw [H3 _ 1 4 3 rfl, H3 _ 2 4 2 rfl]
      simp only [u2, u3, u4]
      norm_num
    · rw [H3 _ 1 5 4 rfl, H3 _ 2 5 3 rfl]
      simp only [u3, u4, u5]
      norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    rw [H3 _ 1 (m + 6) (m + 5) rfl, H3 _ 2 (m + 6) (m + 4) rfl]
    simp only [show ¬ (m + 6 = 5) from by omega, show ¬ (m + 6 = 3) from by omega,
      show ¬ (m + 6 = 2) from by omega, show ¬ (m + 6 = 1) from by omega, if_false]
    have r6 : a (m + 6) = 2 * a (m + 5) + 11 := rfl
    have r5 : a (m + 5) = 2 * a (m + 4) + 11 := rfl
    linarith
