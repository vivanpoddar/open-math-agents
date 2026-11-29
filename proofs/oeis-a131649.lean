import OMAStatements.S_oeis_a131649
import Mathlib

open OMA.S_oeis_a131649 PowerSeries

namespace OMA.P

lemma uv (k : ℕ) (hk : 2 ≤ k) : a (k + 3) = 3 * (k : ℤ) ^ 2 + k + 2 := by
  unfold a
  rw [if_neg (by omega), if_neg (by omega)]
  push_cast
  ring

lemma H1 (v : ℕ → ℤ) (d m : ℕ) (h : m < d) : coeff m (X ^ d * mk v) = 0 := by
  rw [coeff_X_pow_mul', if_neg (by omega)]

lemma H3 (v : ℕ → ℤ) (d m k : ℕ) (h : m = k + d) : coeff m (X ^ d * mk v) = v k := by
  subst h
  rw [coeff_X_pow_mul, coeff_mk]

lemma c2' : (C (2 : ℤ) : ℤ⟦X⟧) = 2 := map_ofNat C 2
lemma c3' : (C (3 : ℤ) : ℤ⟦X⟧) = 3 := map_ofNat C 3
lemma c4' : (C (4 : ℤ) : ℤ⟦X⟧) = 4 := map_ofNat C 4

end OMA.P

open OMA.P

theorem OMA.solution : type_of% @OMA.S_oeis_a131649.main := by
  have e : mk (fun k => a (k + 3)) * (X - 1) ^ 3 =
      X ^ 3 * mk (fun k => a (k + 3)) - C 3 * (X ^ 2 * mk (fun k => a (k + 3)))
        + C 3 * (X ^ 1 * mk (fun k => a (k + 3))) - mk (fun k => a (k + 3)) := by
    rw [c3']
    ring
  have e' : (4 * (X - 1) ^ 3 + 2 * X * ((X - 2) ^ 2 * X - 4) : PowerSeries ℤ) =
      C 2 * X ^ 4 - C 4 * X ^ 3 - C 4 * X ^ 2 + C 4 * X ^ 1 - C 4 * X ^ 0 := by
    rw [c2', c4']
    ring
  rw [e, e']
  have u0 : a (0 + 3) = 4 := by decide
  have u1 : a (1 + 3) = 8 := by decide
  have u2 : a (2 + 3) = 16 := by decide
  have u3 : a (3 + 3) = 32 := by decide
  have u4 : a (4 + 3) = 54 := by decide
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mk, coeff_X_pow]
  rcases Nat.lt_or_ge n 5 with h | h
  · interval_cases n
    · rw [H1 _ 3 0 (by norm_num), H1 _ 2 0 (by norm_num), H1 _ 1 0 (by norm_num)]
      simp only [u0]
      norm_num
    · rw [H1 _ 3 1 (by norm_num), H1 _ 2 1 (by norm_num), H3 _ 1 1 0 rfl]
      simp only [u0, u1]
      norm_num
    · rw [H1 _ 3 2 (by norm_num), H3 _ 2 2 0 rfl, H3 _ 1 2 1 rfl]
      simp only [u0, u1, u2]
      norm_num
    · rw [H3 _ 3 3 0 rfl, H3 _ 2 3 1 rfl, H3 _ 1 3 2 rfl]
      simp only [u0, u1, u2, u3]
      norm_num
    · rw [H3 _ 3 4 1 rfl, H3 _ 2 4 2 rfl, H3 _ 1 4 3 rfl]
      simp only [u0, u1, u2, u3, u4]
      norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    rw [H3 _ 3 (m + 5) (m + 2) rfl, H3 _ 2 (m + 5) (m + 3) rfl, H3 _ 1 (m + 5) (m + 4) rfl]
    simp only [show ¬ (m + 5 = 4) from by omega, show ¬ (m + 5 = 3) from by omega,
      show ¬ (m + 5 = 2) from by omega, show ¬ (m + 5 = 1) from by omega,
      show ¬ (m + 5 = 0) from by omega, if_false]
    rw [uv (m + 2) (by omega), uv (m + 3) (by omega), uv (m + 4) (by omega), uv (m + 5) (by omega)]
    push_cast
    ring
