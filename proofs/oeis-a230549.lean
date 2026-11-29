import OMAStatements.S_oeis_a230549
import Mathlib

open OMA.S_oeis_a230549 PowerSeries

namespace OMA.P

lemma av0 (q : ℕ) : a (6 * q) = (6 * (q : ℤ) + 0) ^ 2 - 4 * ((3 * (q : ℤ) + 0) * (2 * (q : ℤ) + 0) + 0) := by
  unfold a patterns
  rw [show (6 * q) / 2 = 3 * q + 0 from by omega, show (6 * q) / 3 = 2 * q + 0 from by omega,
    show (6 * q) % 2 = 0 from by omega, show (6 * q) % 3 = 0 from by omega,
    if_neg (by decide)]
  push_cast
  ring
lemma av1 (q : ℕ) : a (6 * q + 1) = (6 * (q : ℤ) + 1) ^ 2 - 4 * ((3 * (q : ℤ) + 0) * (2 * (q : ℤ) + 0) + 1) := by
  unfold a patterns
  rw [show (6 * q + 1) / 2 = 3 * q + 0 from by omega, show (6 * q + 1) / 3 = 2 * q + 0 from by omega,
    show (6 * q + 1) % 2 = 1 from by omega, show (6 * q + 1) % 3 = 1 from by omega,
    if_pos (by decide)]
  push_cast
  ring
lemma av2 (q : ℕ) : a (6 * q + 2) = (6 * (q : ℤ) + 2) ^ 2 - 4 * ((3 * (q : ℤ) + 1) * (2 * (q : ℤ) + 0) + 0) := by
  unfold a patterns
  rw [show (6 * q + 2) / 2 = 3 * q + 1 from by omega, show (6 * q + 2) / 3 = 2 * q + 0 from by omega,
    show (6 * q + 2) % 2 = 0 from by omega, show (6 * q + 2) % 3 = 2 from by omega,
    if_neg (by decide)]
  push_cast
  ring
lemma av3 (q : ℕ) : a (6 * q + 3) = (6 * (q : ℤ) + 3) ^ 2 - 4 * ((3 * (q : ℤ) + 1) * (2 * (q : ℤ) + 1) + 0) := by
  unfold a patterns
  rw [show (6 * q + 3) / 2 = 3 * q + 1 from by omega, show (6 * q + 3) / 3 = 2 * q + 1 from by omega,
    show (6 * q + 3) % 2 = 1 from by omega, show (6 * q + 3) % 3 = 0 from by omega,
    if_neg (by decide)]
  push_cast
  ring
lemma av4 (q : ℕ) : a (6 * q + 4) = (6 * (q : ℤ) + 4) ^ 2 - 4 * ((3 * (q : ℤ) + 2) * (2 * (q : ℤ) + 1) + 0) := by
  unfold a patterns
  rw [show (6 * q + 4) / 2 = 3 * q + 2 from by omega, show (6 * q + 4) / 3 = 2 * q + 1 from by omega,
    show (6 * q + 4) % 2 = 0 from by omega, show (6 * q + 4) % 3 = 1 from by omega,
    if_neg (by decide)]
  push_cast
  ring
lemma av5 (q : ℕ) : a (6 * q + 5) = (6 * (q : ℤ) + 5) ^ 2 - 4 * ((3 * (q : ℤ) + 2) * (2 * (q : ℤ) + 1) + 1) := by
  unfold a patterns
  rw [show (6 * q + 5) / 2 = 3 * q + 2 from by omega, show (6 * q + 5) / 3 = 2 * q + 1 from by omega,
    show (6 * q + 5) % 2 = 1 from by omega, show (6 * q + 5) % 3 = 2 from by omega,
    if_pos (by decide)]
  push_cast
  ring

set_option maxHeartbeats 1600000 in
lemma a_rec (m : ℕ) : a (m + 13) - a (m + 11) - a (m + 10) + a (m + 8) - a (m + 7) + a (m + 5) + a (m + 4) - a (m + 2) = 0 := by
  obtain ⟨q, hm⟩ : ∃ q, m = 6 * q + 0 ∨ m = 6 * q + 1 ∨ m = 6 * q + 2 ∨ m = 6 * q + 3 ∨ m = 6 * q + 4 ∨ m = 6 * q + 5 :=
    ⟨m / 6, by omega⟩
  rcases hm with hm | hm | hm | hm | hm | hm
  · subst hm
    have e0 : 6 * q + 0 + 13 = 6 * (q + 2) + 1 := by ring
    have e2 : 6 * q + 0 + 11 = 6 * (q + 1) + 5 := by ring
    have e3 : 6 * q + 0 + 10 = 6 * (q + 1) + 4 := by ring
    have e5 : 6 * q + 0 + 8 = 6 * (q + 1) + 2 := by ring
    have e6 : 6 * q + 0 + 7 = 6 * (q + 1) + 1 := by ring
    have e8 : 6 * q + 0 + 5 = 6 * q + 5 := by ring
    have e9 : 6 * q + 0 + 4 = 6 * q + 4 := by ring
    have e11 : 6 * q + 0 + 2 = 6 * q + 2 := by ring
    rw [e0, av1 (q + 2), e2, av5 (q + 1), e3, av4 (q + 1), e5, av2 (q + 1), e6, av1 (q + 1), e8, av5 q, e9, av4 q, e11, av2 q]
    push_cast
    ring
  · subst hm
    have e0 : 6 * q + 1 + 13 = 6 * (q + 2) + 2 := by ring
    have e2 : 6 * q + 1 + 11 = 6 * (q + 2) := by ring
    have e3 : 6 * q + 1 + 10 = 6 * (q + 1) + 5 := by ring
    have e5 : 6 * q + 1 + 8 = 6 * (q + 1) + 3 := by ring
    have e6 : 6 * q + 1 + 7 = 6 * (q + 1) + 2 := by ring
    have e8 : 6 * q + 1 + 5 = 6 * (q + 1) := by ring
    have e9 : 6 * q + 1 + 4 = 6 * q + 5 := by ring
    have e11 : 6 * q + 1 + 2 = 6 * q + 3 := by ring
    rw [e0, av2 (q + 2), e2, av0 (q + 2), e3, av5 (q + 1), e5, av3 (q + 1), e6, av2 (q + 1), e8, av0 (q + 1), e9, av5 q, e11, av3 q]
    push_cast
    ring
  · subst hm
    have e0 : 6 * q + 2 + 13 = 6 * (q + 2) + 3 := by ring
    have e2 : 6 * q + 2 + 11 = 6 * (q + 2) + 1 := by ring
    have e3 : 6 * q + 2 + 10 = 6 * (q + 2) := by ring
    have e5 : 6 * q + 2 + 8 = 6 * (q + 1) + 4 := by ring
    have e6 : 6 * q + 2 + 7 = 6 * (q + 1) + 3 := by ring
    have e8 : 6 * q + 2 + 5 = 6 * (q + 1) + 1 := by ring
    have e9 : 6 * q + 2 + 4 = 6 * (q + 1) := by ring
    have e11 : 6 * q + 2 + 2 = 6 * q + 4 := by ring
    rw [e0, av3 (q + 2), e2, av1 (q + 2), e3, av0 (q + 2), e5, av4 (q + 1), e6, av3 (q + 1), e8, av1 (q + 1), e9, av0 (q + 1), e11, av4 q]
    push_cast
    ring
  · subst hm
    have e0 : 6 * q + 3 + 13 = 6 * (q + 2) + 4 := by ring
    have e2 : 6 * q + 3 + 11 = 6 * (q + 2) + 2 := by ring
    have e3 : 6 * q + 3 + 10 = 6 * (q + 2) + 1 := by ring
    have e5 : 6 * q + 3 + 8 = 6 * (q + 1) + 5 := by ring
    have e6 : 6 * q + 3 + 7 = 6 * (q + 1) + 4 := by ring
    have e8 : 6 * q + 3 + 5 = 6 * (q + 1) + 2 := by ring
    have e9 : 6 * q + 3 + 4 = 6 * (q + 1) + 1 := by ring
    have e11 : 6 * q + 3 + 2 = 6 * q + 5 := by ring
    rw [e0, av4 (q + 2), e2, av2 (q + 2), e3, av1 (q + 2), e5, av5 (q + 1), e6, av4 (q + 1), e8, av2 (q + 1), e9, av1 (q + 1), e11, av5 q]
    push_cast
    ring
  · subst hm
    have e0 : 6 * q + 4 + 13 = 6 * (q + 2) + 5 := by ring
    have e2 : 6 * q + 4 + 11 = 6 * (q + 2) + 3 := by ring
    have e3 : 6 * q + 4 + 10 = 6 * (q + 2) + 2 := by ring
    have e5 : 6 * q + 4 + 8 = 6 * (q + 2) := by ring
    have e6 : 6 * q + 4 + 7 = 6 * (q + 1) + 5 := by ring
    have e8 : 6 * q + 4 + 5 = 6 * (q + 1) + 3 := by ring
    have e9 : 6 * q + 4 + 4 = 6 * (q + 1) + 2 := by ring
    have e11 : 6 * q + 4 + 2 = 6 * (q + 1) := by ring
    rw [e0, av5 (q + 2), e2, av3 (q + 2), e3, av2 (q + 2), e5, av0 (q + 2), e6, av5 (q + 1), e8, av3 (q + 1), e9, av2 (q + 1), e11, av0 (q + 1)]
    push_cast
    ring
  · subst hm
    have e0 : 6 * q + 5 + 13 = 6 * (q + 3) := by ring
    have e2 : 6 * q + 5 + 11 = 6 * (q + 2) + 4 := by ring
    have e3 : 6 * q + 5 + 10 = 6 * (q + 2) + 3 := by ring
    have e5 : 6 * q + 5 + 8 = 6 * (q + 2) + 1 := by ring
    have e6 : 6 * q + 5 + 7 = 6 * (q + 2) := by ring
    have e8 : 6 * q + 5 + 5 = 6 * (q + 1) + 4 := by ring
    have e9 : 6 * q + 5 + 4 = 6 * (q + 1) + 3 := by ring
    have e11 : 6 * q + 5 + 2 = 6 * (q + 1) + 1 := by ring
    rw [e0, av0 (q + 3), e2, av4 (q + 2), e3, av3 (q + 2), e5, av1 (q + 2), e6, av0 (q + 2), e8, av4 (q + 1), e9, av3 (q + 1), e11, av1 (q + 1)]
    push_cast
    ring

lemma H1 (v : ℕ → ℤ) (d m : ℕ) (h : m < d) : coeff m (X ^ d * mk v) = 0 := by
  rw [coeff_X_pow_mul', if_neg (by omega)]

lemma H3 (v : ℕ → ℤ) (d m k : ℕ) (h : m = k + d) : coeff m (X ^ d * mk v) = v k := by
  subst h
  rw [coeff_X_pow_mul, coeff_mk]

lemma c3' : (C (3 : ℤ) : ℤ⟦X⟧) = 3 := map_ofNat C 3
lemma c4' : (C (4 : ℤ) : ℤ⟦X⟧) = 4 := map_ofNat C 4
lemma c5' : (C (5 : ℤ) : ℤ⟦X⟧) = 5 := map_ofNat C 5
lemma c8' : (C (8 : ℤ) : ℤ⟦X⟧) = 8 := map_ofNat C 8

set_option maxHeartbeats 3200000 in
lemma gf (u : ℕ → ℤ) (hu : ∀ n, u n = if 2 ≤ n then a n else 0) :
    mk u * ((1 + X ^ 3) * (1 - X ^ 3) ^ 2 * (1 - X ^ 2) : PowerSeries ℤ) =
    X ^ 2 * (-3 * X ^ 10 - 4 * X ^ 8 + 3 * X ^ 7 + 8 * X ^ 6 + 4 * X ^ 5 - X ^ 4 + 4 * X ^ 3
      + 4 * X ^ 2 + 5 * X + 4) := by
  have e : mk u * ((1 + X ^ 3) * (1 - X ^ 3) ^ 2 * (1 - X ^ 2) : PowerSeries ℤ)
      = mk u - X ^ 2 * mk u - X ^ 3 * mk u + X ^ 5 * mk u - X ^ 6 * mk u + X ^ 8 * mk u + X ^ 9 * mk u - X ^ 11 * mk u := by
    rw []
    ring
  have e' : (X ^ 2 * (-3 * X ^ 10 - 4 * X ^ 8 + 3 * X ^ 7 + 8 * X ^ 6 + 4 * X ^ 5 - X ^ 4 + 4 * X ^ 3
      + 4 * X ^ 2 + 5 * X + 4) : PowerSeries ℤ)
      = C 4 * X ^ 2 + C 5 * X ^ 3 + C 4 * X ^ 4 + C 4 * X ^ 5 - X ^ 6 + C 4 * X ^ 7 + C 8 * X ^ 8 + C 3 * X ^ 9 - C 4 * X ^ 10 - C 3 * X ^ 12 := by
    rw [c3', c4', c5', c8']
    ring
  rw [e, e']
  have hu2 : ∀ n, 2 ≤ n → u n = a n := by
    intro n hn
    rw [hu, if_pos hn]
  have u0 : u 0 = 0 := by rw [hu]; decide
  have u1 : u 1 = 0 := by rw [hu]; decide
  have u2 : u 2 = 4 := by rw [hu]; decide
  have u3 : u 3 = 5 := by rw [hu]; decide
  have u4 : u 4 = 8 := by rw [hu]; decide
  have u5 : u 5 = 13 := by rw [hu]; decide
  have u6 : u 6 = 12 := by rw [hu]; decide
  have u7 : u 7 = 21 := by rw [hu]; decide
  have u8 : u 8 = 32 := by rw [hu]; decide
  have u9 : u 9 = 33 := by rw [hu]; decide
  have u10 : u 10 = 40 := by rw [hu]; decide
  have u11 : u 11 = 57 := by rw [hu]; decide
  have u12 : u 12 = 48 := by rw [hu]; decide
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mk, coeff_X_pow]
  rcases Nat.lt_or_ge n 13 with h | h
  · interval_cases n
    · rw [H1 _ 2 0 (by norm_num), H1 _ 3 0 (by norm_num), H1 _ 5 0 (by norm_num), H1 _ 6 0 (by norm_num), H1 _ 8 0 (by norm_num), H1 _ 9 0 (by norm_num), H1 _ 11 0 (by norm_num)]
      simp only [u0]
      norm_num
    · rw [H1 _ 2 1 (by norm_num), H1 _ 3 1 (by norm_num), H1 _ 5 1 (by norm_num), H1 _ 6 1 (by norm_num), H1 _ 8 1 (by norm_num), H1 _ 9 1 (by norm_num), H1 _ 11 1 (by norm_num)]
      simp only [u0, u1]
      norm_num
    · rw [H3 _ 2 2 0 rfl, H1 _ 3 2 (by norm_num), H1 _ 5 2 (by norm_num), H1 _ 6 2 (by norm_num), H1 _ 8 2 (by norm_num), H1 _ 9 2 (by norm_num), H1 _ 11 2 (by norm_num)]
      simp only [u0, u1, u2]
      norm_num
    · rw [H3 _ 2 3 1 rfl, H3 _ 3 3 0 rfl, H1 _ 5 3 (by norm_num), H1 _ 6 3 (by norm_num), H1 _ 8 3 (by norm_num), H1 _ 9 3 (by norm_num), H1 _ 11 3 (by norm_num)]
      simp only [u0, u1, u2, u3]
      norm_num
    · rw [H3 _ 2 4 2 rfl, H3 _ 3 4 1 rfl, H1 _ 5 4 (by norm_num), H1 _ 6 4 (by norm_num), H1 _ 8 4 (by norm_num), H1 _ 9 4 (by norm_num), H1 _ 11 4 (by norm_num)]
      simp only [u0, u1, u2, u3, u4]
      norm_num
    · rw [H3 _ 2 5 3 rfl, H3 _ 3 5 2 rfl, H3 _ 5 5 0 rfl, H1 _ 6 5 (by norm_num), H1 _ 8 5 (by norm_num), H1 _ 9 5 (by norm_num), H1 _ 11 5 (by norm_num)]
      simp only [u0, u1, u2, u3, u4, u5]
      norm_num
    · rw [H3 _ 2 6 4 rfl, H3 _ 3 6 3 rfl, H3 _ 5 6 1 rfl, H3 _ 6 6 0 rfl, H1 _ 8 6 (by norm_num), H1 _ 9 6 (by norm_num), H1 _ 11 6 (by norm_num)]
      simp only [u0, u1, u2, u3, u4, u5, u6]
      norm_num
    · rw [H3 _ 2 7 5 rfl, H3 _ 3 7 4 rfl, H3 _ 5 7 2 rfl, H3 _ 6 7 1 rfl, H1 _ 8 7 (by norm_num), H1 _ 9 7 (by norm_num), H1 _ 11 7 (by norm_num)]
      simp only [u0, u1, u2, u3, u4, u5, u6, u7]
      norm_num
    · rw [H3 _ 2 8 6 rfl, H3 _ 3 8 5 rfl, H3 _ 5 8 3 rfl, H3 _ 6 8 2 rfl, H3 _ 8 8 0 rfl, H1 _ 9 8 (by norm_num), H1 _ 11 8 (by norm_num)]
      simp only [u0, u1, u2, u3, u4, u5, u6, u7, u8]
      norm_num
    · rw [H3 _ 2 9 7 rfl, H3 _ 3 9 6 rfl, H3 _ 5 9 4 rfl, H3 _ 6 9 3 rfl, H3 _ 8 9 1 rfl, H3 _ 9 9 0 rfl, H1 _ 11 9 (by norm_num)]
      simp only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9]
      norm_num
    · rw [H3 _ 2 10 8 rfl, H3 _ 3 10 7 rfl, H3 _ 5 10 5 rfl, H3 _ 6 10 4 rfl, H3 _ 8 10 2 rfl, H3 _ 9 10 1 rfl, H1 _ 11 10 (by norm_num)]
      simp only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10]
      norm_num
    · rw [H3 _ 2 11 9 rfl, H3 _ 3 11 8 rfl, H3 _ 5 11 6 rfl, H3 _ 6 11 5 rfl, H3 _ 8 11 3 rfl, H3 _ 9 11 2 rfl, H3 _ 11 11 0 rfl]
      simp only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11]
      norm_num
    · rw [H3 _ 2 12 10 rfl, H3 _ 3 12 9 rfl, H3 _ 5 12 7 rfl, H3 _ 6 12 6 rfl, H3 _ 8 12 4 rfl, H3 _ 9 12 3 rfl, H3 _ 11 12 1 rfl]
      simp only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12]
      norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
    have r := a_rec m
    rw [H3 _ 2 (m + 13) (m + 11) rfl, H3 _ 3 (m + 13) (m + 10) rfl, H3 _ 5 (m + 13) (m + 8) rfl, H3 _ 6 (m + 13) (m + 7) rfl, H3 _ 8 (m + 13) (m + 5) rfl, H3 _ 9 (m + 13) (m + 4) rfl, H3 _ 11 (m + 13) (m + 2) rfl, hu2 (m + 13) (by omega), hu2 (m + 11) (by omega), hu2 (m + 10) (by omega), hu2 (m + 8) (by omega), hu2 (m + 7) (by omega), hu2 (m + 5) (by omega), hu2 (m + 4) (by omega), hu2 (m + 2) (by omega)]
    simp only [show ¬ (m + 13 = 2) from by omega, show ¬ (m + 13 = 3) from by omega, show ¬ (m + 13 = 4) from by omega, show ¬ (m + 13 = 5) from by omega, show ¬ (m + 13 = 6) from by omega, show ¬ (m + 13 = 7) from by omega, show ¬ (m + 13 = 8) from by omega, show ¬ (m + 13 = 9) from by omega, show ¬ (m + 13 = 10) from by omega, show ¬ (m + 13 = 12) from by omega, if_false]
    linarith

end OMA.P

theorem OMA.solution : type_of% @OMA.S_oeis_a230549.main :=
  OMA.P.gf _ (fun _ => rfl)
