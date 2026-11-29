import OMAStatements.S_oeis_a294973
import Mathlib

open OMA.S_oeis_a294973 PowerSeries

namespace OMA.P

lemma step (n : ℕ) : q (n + 2) = tailCoeff (n + 2) * q (n + 1) + q n := rfl

lemma tc0 (m : ℕ) (h : m % 4 = 0) : tailCoeff m = 2 := by
  unfold tailCoeff
  rw [h]
  rfl

lemma tc1 (m : ℕ) (h : m % 4 = 1) : tailCoeff m = 3 := by
  unfold tailCoeff
  rw [h]
  rfl

lemma tc2 (m : ℕ) (h : m % 4 = 2) : tailCoeff m = 10 := by
  unfold tailCoeff
  rw [h]
  rfl

lemma tc3 (m : ℕ) (h : m % 4 = 3) : tailCoeff m = 3 := by
  unfold tailCoeff
  rw [h]
  rfl

lemma rec8 (m : ℕ) : (q (m + 8) : ℤ) = 254 * (q (m + 4) : ℤ) - (q m : ℤ) := by
  obtain ⟨j, hm⟩ : ∃ j, m = 4 * j ∨ m = 4 * j + 1 ∨ m = 4 * j + 2 ∨ m = 4 * j + 3 := ⟨m / 4, by omega⟩
  rcases hm with hm | hm | hm | hm
  · subst hm
    have s2 : q (4 * j + 2) = 10 * q (4 * j + 1) + q (4 * j) := by
      have h := step (4 * j)
      rw [tc2 (4 * j + 2) (by omega)] at h
      exact h
    have s3 : q (4 * j + 3) = 3 * q (4 * j + 2) + q (4 * j + 1) := by
      have h := step (4 * j + 1)
      rw [tc3 (4 * j + 3) (by omega)] at h
      exact h
    have s4 : q (4 * j + 4) = 2 * q (4 * j + 3) + q (4 * j + 2) := by
      have h := step (4 * j + 2)
      rw [tc0 (4 * j + 4) (by omega)] at h
      exact h
    have s5 : q (4 * j + 5) = 3 * q (4 * j + 4) + q (4 * j + 3) := by
      have h := step (4 * j + 3)
      rw [tc1 (4 * j + 5) (by omega)] at h
      exact h
    have s6 : q (4 * j + 6) = 10 * q (4 * j + 5) + q (4 * j + 4) := by
      have h := step (4 * j + 4)
      rw [tc2 (4 * j + 6) (by omega)] at h
      exact h
    have s7 : q (4 * j + 7) = 3 * q (4 * j + 6) + q (4 * j + 5) := by
      have h := step (4 * j + 5)
      rw [tc3 (4 * j + 7) (by omega)] at h
      exact h
    have s8 : q (4 * j + 8) = 2 * q (4 * j + 7) + q (4 * j + 6) := by
      have h := step (4 * j + 6)
      rw [tc0 (4 * j + 8) (by omega)] at h
      exact h
    show (q (4 * j + 8) : ℤ) = 254 * (q (4 * j + 4) : ℤ) - (q (4 * j) : ℤ)
    rw [show 4 * j + 8 = 4 * j + 8 from by ring, show 4 * j + 4 = 4 * j + 4 from by ring]
    omega
  · subst hm
    have s2 : q (4 * j + 3) = 3 * q (4 * j + 2) + q (4 * j + 1) := by
      have h := step (4 * j + 1)
      rw [tc3 (4 * j + 3) (by omega)] at h
      exact h
    have s3 : q (4 * j + 4) = 2 * q (4 * j + 3) + q (4 * j + 2) := by
      have h := step (4 * j + 2)
      rw [tc0 (4 * j + 4) (by omega)] at h
      exact h
    have s4 : q (4 * j + 5) = 3 * q (4 * j + 4) + q (4 * j + 3) := by
      have h := step (4 * j + 3)
      rw [tc1 (4 * j + 5) (by omega)] at h
      exact h
    have s5 : q (4 * j + 6) = 10 * q (4 * j + 5) + q (4 * j + 4) := by
      have h := step (4 * j + 4)
      rw [tc2 (4 * j + 6) (by omega)] at h
      exact h
    have s6 : q (4 * j + 7) = 3 * q (4 * j + 6) + q (4 * j + 5) := by
      have h := step (4 * j + 5)
      rw [tc3 (4 * j + 7) (by omega)] at h
      exact h
    have s7 : q (4 * j + 8) = 2 * q (4 * j + 7) + q (4 * j + 6) := by
      have h := step (4 * j + 6)
      rw [tc0 (4 * j + 8) (by omega)] at h
      exact h
    have s8 : q (4 * j + 9) = 3 * q (4 * j + 8) + q (4 * j + 7) := by
      have h := step (4 * j + 7)
      rw [tc1 (4 * j + 9) (by omega)] at h
      exact h
    show (q (4 * j + 1 + 8) : ℤ) = 254 * (q (4 * j + 1 + 4) : ℤ) - (q (4 * j + 1) : ℤ)
    rw [show 4 * j + 1 + 8 = 4 * j + 9 from by ring, show 4 * j + 1 + 4 = 4 * j + 5 from by ring]
    omega
  · subst hm
    have s2 : q (4 * j + 4) = 2 * q (4 * j + 3) + q (4 * j + 2) := by
      have h := step (4 * j + 2)
      rw [tc0 (4 * j + 4) (by omega)] at h
      exact h
    have s3 : q (4 * j + 5) = 3 * q (4 * j + 4) + q (4 * j + 3) := by
      have h := step (4 * j + 3)
      rw [tc1 (4 * j + 5) (by omega)] at h
      exact h
    have s4 : q (4 * j + 6) = 10 * q (4 * j + 5) + q (4 * j + 4) := by
      have h := step (4 * j + 4)
      rw [tc2 (4 * j + 6) (by omega)] at h
      exact h
    have s5 : q (4 * j + 7) = 3 * q (4 * j + 6) + q (4 * j + 5) := by
      have h := step (4 * j + 5)
      rw [tc3 (4 * j + 7) (by omega)] at h
      exact h
    have s6 : q (4 * j + 8) = 2 * q (4 * j + 7) + q (4 * j + 6) := by
      have h := step (4 * j + 6)
      rw [tc0 (4 * j + 8) (by omega)] at h
      exact h
    have s7 : q (4 * j + 9) = 3 * q (4 * j + 8) + q (4 * j + 7) := by
      have h := step (4 * j + 7)
      rw [tc1 (4 * j + 9) (by omega)] at h
      exact h
    have s8 : q (4 * j + 10) = 10 * q (4 * j + 9) + q (4 * j + 8) := by
      have h := step (4 * j + 8)
      rw [tc2 (4 * j + 10) (by omega)] at h
      exact h
    show (q (4 * j + 2 + 8) : ℤ) = 254 * (q (4 * j + 2 + 4) : ℤ) - (q (4 * j + 2) : ℤ)
    rw [show 4 * j + 2 + 8 = 4 * j + 10 from by ring, show 4 * j + 2 + 4 = 4 * j + 6 from by ring]
    omega
  · subst hm
    have s2 : q (4 * j + 5) = 3 * q (4 * j + 4) + q (4 * j + 3) := by
      have h := step (4 * j + 3)
      rw [tc1 (4 * j + 5) (by omega)] at h
      exact h
    have s3 : q (4 * j + 6) = 10 * q (4 * j + 5) + q (4 * j + 4) := by
      have h := step (4 * j + 4)
      rw [tc2 (4 * j + 6) (by omega)] at h
      exact h
    have s4 : q (4 * j + 7) = 3 * q (4 * j + 6) + q (4 * j + 5) := by
      have h := step (4 * j + 5)
      rw [tc3 (4 * j + 7) (by omega)] at h
      exact h
    have s5 : q (4 * j + 8) = 2 * q (4 * j + 7) + q (4 * j + 6) := by
      have h := step (4 * j + 6)
      rw [tc0 (4 * j + 8) (by omega)] at h
      exact h
    have s6 : q (4 * j + 9) = 3 * q (4 * j + 8) + q (4 * j + 7) := by
      have h := step (4 * j + 7)
      rw [tc1 (4 * j + 9) (by omega)] at h
      exact h
    have s7 : q (4 * j + 10) = 10 * q (4 * j + 9) + q (4 * j + 8) := by
      have h := step (4 * j + 8)
      rw [tc2 (4 * j + 10) (by omega)] at h
      exact h
    have s8 : q (4 * j + 11) = 3 * q (4 * j + 10) + q (4 * j + 9) := by
      have h := step (4 * j + 9)
      rw [tc3 (4 * j + 11) (by omega)] at h
      exact h
    show (q (4 * j + 3 + 8) : ℤ) = 254 * (q (4 * j + 3 + 4) : ℤ) - (q (4 * j + 3) : ℤ)
    rw [show 4 * j + 3 + 8 = 4 * j + 11 from by ring, show 4 * j + 3 + 4 = 4 * j + 7 from by ring]
    omega

lemma H1 (v : ℕ → ℤ) (d m : ℕ) (h : m < d) : coeff m (X ^ d * mk v) = 0 := by
  rw [coeff_X_pow_mul', if_neg (by omega)]

lemma H3 (v : ℕ → ℤ) (d m k : ℕ) (h : m = k + d) : coeff m (X ^ d * mk v) = v k := by
  subst h
  rw [coeff_X_pow_mul, coeff_mk]

lemma c3 : (C (3 : ℤ) : ℤ⟦X⟧) = 3 := map_ofNat C 3
lemma c31 : (C (31 : ℤ) : ℤ⟦X⟧) = 31 := map_ofNat C 31
lemma c96 : (C (96 : ℤ) : ℤ⟦X⟧) = 96 := map_ofNat C 96
lemma c254 : (C (254 : ℤ) : ℤ⟦X⟧) = 254 := map_ofNat C 254

set_option maxHeartbeats 1600000 in
lemma gf (u : ℕ → ℤ) (hu : ∀ n, u n = (q n : ℤ)) :
    mk u * ((1 - 16 * X ^ 2 + X ^ 4) * (1 + 16 * X ^ 2 + X ^ 4))
      = (1 + 3 * X - X ^ 2) * (1 + 32 * X ^ 2 + X ^ 4) := by
  have e : mk u * ((1 - 16 * X ^ 2 + X ^ 4) * (1 + 16 * X ^ 2 + X ^ 4))
      = mk u - C 254 * (X ^ 4 * mk u) + X ^ 8 * mk u := by
    rw [c254]
    ring
  have e' : ((1 + 3 * X - X ^ 2) * (1 + 32 * X ^ 2 + X ^ 4) : ℤ⟦X⟧)
      = 1 + C 3 * X ^ 1 + C 31 * X ^ 2 + C 96 * X ^ 3 - C 31 * X ^ 4 + C 3 * X ^ 5 - X ^ 6 := by
    rw [c3, c31, c96]
    ring
  rw [e, e']
  have u0 : u 0 = 1 := by rw [hu]; exact_mod_cast (by decide : q 0 = 1)
  have u1 : u 1 = 3 := by rw [hu]; exact_mod_cast (by decide : q 1 = 3)
  have u2 : u 2 = 31 := by rw [hu]; exact_mod_cast (by decide : q 2 = 31)
  have u3 : u 3 = 96 := by rw [hu]; exact_mod_cast (by decide : q 3 = 96)
  have u4 : u 4 = 223 := by rw [hu]; exact_mod_cast (by decide : q 4 = 223)
  have u5 : u 5 = 765 := by rw [hu]; exact_mod_cast (by decide : q 5 = 765)
  have u6 : u 6 = 7873 := by rw [hu]; exact_mod_cast (by decide : q 6 = 7873)
  have u7 : u 7 = 24384 := by rw [hu]; exact_mod_cast (by decide : q 7 = 24384)
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mk, coeff_one, coeff_X_pow]
  rcases Nat.lt_or_ge n 8 with h | h
  · interval_cases n
    · rw [H1 _ 4 0 (by norm_num), H1 _ 8 0 (by norm_num)]
      simp only [u0]
      norm_num
    · rw [H1 _ 4 1 (by norm_num), H1 _ 8 1 (by norm_num)]
      simp only [u0, u1]
      norm_num
    · rw [H1 _ 4 2 (by norm_num), H1 _ 8 2 (by norm_num)]
      simp only [u0, u1, u2]
      norm_num
    · rw [H1 _ 4 3 (by norm_num), H1 _ 8 3 (by norm_num)]
      simp only [u0, u1, u2, u3]
      norm_num
    · rw [H3 _ 4 4 0 rfl, H1 _ 8 4 (by norm_num)]
      simp only [u0, u1, u2, u3, u4]
      norm_num
    · rw [H3 _ 4 5 1 rfl, H1 _ 8 5 (by norm_num)]
      simp only [u0, u1, u2, u3, u4, u5]
      norm_num
    · rw [H3 _ 4 6 2 rfl, H1 _ 8 6 (by norm_num)]
      simp only [u0, u1, u2, u3, u4, u5, u6]
      norm_num
    · rw [H3 _ 4 7 3 rfl, H1 _ 8 7 (by norm_num)]
      simp only [u0, u1, u2, u3, u4, u5, u6, u7]
      norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    have r := rec8 m
    rw [H3 _ 4 (m + 8) (m + 4) rfl, H3 _ 8 (m + 8) m rfl]
    simp only [hu, show ¬ (m + 8 = 0) from by omega, show ¬ (m + 8 = 1) from by omega,
      show ¬ (m + 8 = 2) from by omega, show ¬ (m + 8 = 3) from by omega,
      show ¬ (m + 8 = 4) from by omega, show ¬ (m + 8 = 5) from by omega,
      show ¬ (m + 8 = 6) from by omega, if_false]
    linarith

end OMA.P

theorem OMA.solution : type_of% @OMA.S_oeis_a294973.main := by
  refine ⟨?_, OMA.P.gf _ (fun _ => rfl)⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
  rw [show m + 8 - 4 = m + 4 from by omega, show m + 8 - 8 = m from by omega]
  exact OMA.P.rec8 m
