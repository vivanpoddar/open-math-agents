import OMAStatements.S_oeis_a140462
import Mathlib

open OMA.S_oeis_a140462 PowerSeries

namespace OMA.P

lemma av0 (q : ℕ) : a (3 * q) = 5 / 2 * (q : ℚ) ^ 3 - 3 / 2 * (q : ℚ) ^ 2 := by
  unfold a
  rw [if_pos (by omega), show (3 * q) / 3 = q from by omega]
lemma av1 (q : ℕ) : a (3 * q + 1) = 5 / 2 * (q : ℚ) ^ 3 + (q : ℚ) ^ 2 - 1 / 2 * (q : ℚ) := by
  unfold a
  rw [if_neg (by omega), if_pos (by omega), show (3 * q + 1) / 3 = q from by omega]
lemma av2 (q : ℕ) : a (3 * q + 2) = 5 / 2 * (q : ℚ) ^ 3 + 7 / 2 * (q : ℚ) ^ 2 + (q : ℚ) := by
  unfold a
  rw [if_neg (by omega), if_neg (by omega), show (3 * q + 2) / 3 = q from by omega]

set_option maxHeartbeats 1600000 in
lemma a_rec (m : ℕ) : a (m + 8) - 2 * a (m + 7) + a (m + 6) - 2 * a (m + 5) + 4 * a (m + 4) - 2 * a (m + 3) + a (m + 2) - 2 * a (m + 1) + a (m + 0) = 0 := by
  obtain ⟨q, hm⟩ : ∃ q, m = 3 * q + 0 ∨ m = 3 * q + 1 ∨ m = 3 * q + 2 := ⟨m / 3, by omega⟩
  rcases hm with hm | hm | hm
  · subst hm
    have e0 : 3 * q + 0 + 8 = 3 * (q + 2) + 2 := by ring
    have e1 : 3 * q + 0 + 7 = 3 * (q + 2) + 1 := by ring
    have e2 : 3 * q + 0 + 6 = 3 * (q + 2) := by ring
    have e3 : 3 * q + 0 + 5 = 3 * (q + 1) + 2 := by ring
    have e4 : 3 * q + 0 + 4 = 3 * (q + 1) + 1 := by ring
    have e5 : 3 * q + 0 + 3 = 3 * (q + 1) := by ring
    have e6 : 3 * q + 0 + 2 = 3 * q + 2 := by ring
    have e7 : 3 * q + 0 + 1 = 3 * q + 1 := by ring
    have e8 : 3 * q + 0 + 0 = 3 * q := by ring
    rw [e0, av2 (q + 2), e1, av1 (q + 2), e2, av0 (q + 2), e3, av2 (q + 1), e4, av1 (q + 1), e5, av0 (q + 1), e6, av2 q, e7, av1 q, e8, av0 q]
    push_cast
    ring
  · subst hm
    have e0 : 3 * q + 1 + 8 = 3 * (q + 3) := by ring
    have e1 : 3 * q + 1 + 7 = 3 * (q + 2) + 2 := by ring
    have e2 : 3 * q + 1 + 6 = 3 * (q + 2) + 1 := by ring
    have e3 : 3 * q + 1 + 5 = 3 * (q + 2) := by ring
    have e4 : 3 * q + 1 + 4 = 3 * (q + 1) + 2 := by ring
    have e5 : 3 * q + 1 + 3 = 3 * (q + 1) + 1 := by ring
    have e6 : 3 * q + 1 + 2 = 3 * (q + 1) := by ring
    have e7 : 3 * q + 1 + 1 = 3 * q + 2 := by ring
    have e8 : 3 * q + 1 + 0 = 3 * q + 1 := by ring
    rw [e0, av0 (q + 3), e1, av2 (q + 2), e2, av1 (q + 2), e3, av0 (q + 2), e4, av2 (q + 1), e5, av1 (q + 1), e6, av0 (q + 1), e7, av2 q, e8, av1 q]
    push_cast
    ring
  · subst hm
    have e0 : 3 * q + 2 + 8 = 3 * (q + 3) + 1 := by ring
    have e1 : 3 * q + 2 + 7 = 3 * (q + 3) := by ring
    have e2 : 3 * q + 2 + 6 = 3 * (q + 2) + 2 := by ring
    have e3 : 3 * q + 2 + 5 = 3 * (q + 2) + 1 := by ring
    have e4 : 3 * q + 2 + 4 = 3 * (q + 2) := by ring
    have e5 : 3 * q + 2 + 3 = 3 * (q + 1) + 2 := by ring
    have e6 : 3 * q + 2 + 2 = 3 * (q + 1) + 1 := by ring
    have e7 : 3 * q + 2 + 1 = 3 * (q + 1) := by ring
    have e8 : 3 * q + 2 + 0 = 3 * q + 2 := by ring
    rw [e0, av1 (q + 3), e1, av0 (q + 3), e2, av2 (q + 2), e3, av1 (q + 2), e4, av0 (q + 2), e5, av2 (q + 1), e6, av1 (q + 1), e7, av0 (q + 1), e8, av2 q]
    push_cast
    ring

lemma H1 (v : ℕ → ℚ) (d m : ℕ) (h : m < d) : coeff m (X ^ d * mk v) = 0 := by
  rw [coeff_X_pow_mul', if_neg (by omega)]

lemma H3 (v : ℕ → ℚ) (d m k : ℕ) (h : m = k + d) : coeff m (X ^ d * mk v) = v k := by
  subst h
  rw [coeff_X_pow_mul, coeff_mk]

lemma c2' : (C (2 : ℚ) : ℚ⟦X⟧) = 2 := map_ofNat C 2
lemma c4' : (C (4 : ℚ) : ℚ⟦X⟧) = 4 := map_ofNat C 4

end OMA.P

open OMA.P

set_option maxHeartbeats 3200000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a140462.main := by
  have e : mk a * ((X - 1) ^ 4 * (X ^ 2 + X + 1) ^ 2 : PowerSeries ℚ)
      = mk a - C 2 * (X ^ 1 * mk a) + X ^ 2 * mk a - C 2 * (X ^ 3 * mk a) + C 4 * (X ^ 4 * mk a) - C 2 * (X ^ 5 * mk a) + X ^ 6 * mk a - C 2 * (X ^ 7 * mk a) + X ^ 8 * mk a := by
    rw [c2', c4']
    ring
  have e' : (X ^ 3 * (X ^ 3 + 2 * X ^ 2 + X + 1) : PowerSeries ℚ)
      = X ^ 3 + X ^ 4 + C 2 * X ^ 5 + X ^ 6 := by
    rw [c2']
    ring
  rw [e, e']
  have u0 : a 0 = 0 := by norm_num [a]
  have u1 : a 1 = 0 := by norm_num [a]
  have u2 : a 2 = 0 := by norm_num [a]
  have u3 : a 3 = 1 := by norm_num [a]
  have u4 : a 4 = 3 := by norm_num [a]
  have u5 : a 5 = 7 := by norm_num [a]
  have u6 : a 6 = 14 := by norm_num [a]
  have u7 : a 7 = 23 := by norm_num [a]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mk, coeff_X_pow]
  rcases Nat.lt_or_ge n 8 with h | h
  · interval_cases n
    · rw [H1 _ 1 0 (by norm_num), H1 _ 2 0 (by norm_num), H1 _ 3 0 (by norm_num), H1 _ 4 0 (by norm_num), H1 _ 5 0 (by norm_num), H1 _ 6 0 (by norm_num), H1 _ 7 0 (by norm_num), H1 _ 8 0 (by norm_num)]
      simp only [u0]
      norm_num
    · rw [H3 _ 1 1 0 rfl, H1 _ 2 1 (by norm_num), H1 _ 3 1 (by norm_num), H1 _ 4 1 (by norm_num), H1 _ 5 1 (by norm_num), H1 _ 6 1 (by norm_num), H1 _ 7 1 (by norm_num), H1 _ 8 1 (by norm_num)]
      simp only [u0, u1]
      norm_num
    · rw [H3 _ 1 2 1 rfl, H3 _ 2 2 0 rfl, H1 _ 3 2 (by norm_num), H1 _ 4 2 (by norm_num), H1 _ 5 2 (by norm_num), H1 _ 6 2 (by norm_num), H1 _ 7 2 (by norm_num), H1 _ 8 2 (by norm_num)]
      simp only [u0, u1, u2]
      norm_num
    · rw [H3 _ 1 3 2 rfl, H3 _ 2 3 1 rfl, H3 _ 3 3 0 rfl, H1 _ 4 3 (by norm_num), H1 _ 5 3 (by norm_num), H1 _ 6 3 (by norm_num), H1 _ 7 3 (by norm_num), H1 _ 8 3 (by norm_num)]
      simp only [u0, u1, u2, u3]
      norm_num
    · rw [H3 _ 1 4 3 rfl, H3 _ 2 4 2 rfl, H3 _ 3 4 1 rfl, H3 _ 4 4 0 rfl, H1 _ 5 4 (by norm_num), H1 _ 6 4 (by norm_num), H1 _ 7 4 (by norm_num), H1 _ 8 4 (by norm_num)]
      simp only [u0, u1, u2, u3, u4]
      norm_num
    · rw [H3 _ 1 5 4 rfl, H3 _ 2 5 3 rfl, H3 _ 3 5 2 rfl, H3 _ 4 5 1 rfl, H3 _ 5 5 0 rfl, H1 _ 6 5 (by norm_num), H1 _ 7 5 (by norm_num), H1 _ 8 5 (by norm_num)]
      simp only [u0, u1, u2, u3, u4, u5]
      norm_num
    · rw [H3 _ 1 6 5 rfl, H3 _ 2 6 4 rfl, H3 _ 3 6 3 rfl, H3 _ 4 6 2 rfl, H3 _ 5 6 1 rfl, H3 _ 6 6 0 rfl, H1 _ 7 6 (by norm_num), H1 _ 8 6 (by norm_num)]
      simp only [u0, u1, u2, u3, u4, u5, u6]
      norm_num
    · rw [H3 _ 1 7 6 rfl, H3 _ 2 7 5 rfl, H3 _ 3 7 4 rfl, H3 _ 4 7 3 rfl, H3 _ 5 7 2 rfl, H3 _ 6 7 1 rfl, H3 _ 7 7 0 rfl, H1 _ 8 7 (by norm_num)]
      simp only [u0, u1, u2, u3, u4, u5, u6, u7]
      norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    have r := a_rec m
    rw [H3 _ 1 (m + 8) (m + 7) rfl, H3 _ 2 (m + 8) (m + 6) rfl, H3 _ 3 (m + 8) (m + 5) rfl, H3 _ 4 (m + 8) (m + 4) rfl, H3 _ 5 (m + 8) (m + 3) rfl, H3 _ 6 (m + 8) (m + 2) rfl, H3 _ 7 (m + 8) (m + 1) rfl, H3 _ 8 (m + 8) (m + 0) rfl]
    simp only [show ¬ (m + 8 = 3) from by omega, show ¬ (m + 8 = 4) from by omega, show ¬ (m + 8 = 5) from by omega, show ¬ (m + 8 = 6) from by omega, if_false]
    linarith
