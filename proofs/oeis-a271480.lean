import OMAStatements.S_oeis_a271480
import Mathlib

open OMA.S_oeis_a271480 PowerSeries

namespace OMA.P

/-- The numerator of the closed form. -/
def A (n : ℕ) : ℤ :=
  93 + 3 * (-1) ^ n + 88 * (n : ℤ) + 4 * (n : ℤ) ^ 2 + 8 * (n : ℤ) ^ 3 + 2 * (n : ℤ) ^ 4

lemma A_rec (n : ℕ) :
    A (n + 6) = 4 * A (n + 5) - 5 * A (n + 4) + 5 * A (n + 2) - 4 * A (n + 1) + A n := by
  unfold A
  push_cast
  rcases Nat.even_or_odd n with h | h
  · have e : (-1 : ℤ) ^ n = 1 := h.neg_one_pow
    simp only [pow_add, e]
    ring
  · have e : (-1 : ℤ) ^ n = -1 := h.neg_one_pow
    simp only [pow_add, e]
    ring

lemma dvd96 (n : ℕ) : (96 : ℤ) ∣ A n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 6 with h | h
    · interval_cases n <;> decide
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      rw [A_rec]
      have h5 := ih (m + 5) (by omega)
      have h4 := ih (m + 4) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      exact dvd_add (dvd_sub (dvd_add (dvd_sub (Dvd.dvd.mul_left h5 4) (Dvd.dvd.mul_left h4 5))
        (Dvd.dvd.mul_left h2 5)) (Dvd.dvd.mul_left h1 4)) h0

lemma a96 (n : ℕ) : 96 * a n = A n := by
  have h : a n = A n / 96 := rfl
  rw [h]
  exact Int.mul_ediv_cancel' (dvd96 n)

lemma a_rec (n : ℕ) :
    a (n + 6) = 4 * a (n + 5) - 5 * a (n + 4) + 5 * a (n + 2) - 4 * a (n + 1) + a n := by
  have h := A_rec n
  rw [← a96, ← a96, ← a96, ← a96, ← a96, ← a96] at h
  linarith

lemma H1 (v : ℕ → ℤ) (d m : ℕ) (h : m < d) : coeff m (X ^ d * mk v) = 0 := by
  rw [coeff_X_pow_mul', if_neg (by omega)]

lemma H3 (v : ℕ → ℤ) (d m k : ℕ) (h : m = k + d) : coeff m (X ^ d * mk v) = v k := by
  subst h
  rw [coeff_X_pow_mul, coeff_mk]

lemma c2' : (C (2 : ℤ) : ℤ⟦X⟧) = 2 := map_ofNat C 2
lemma c4' : (C (4 : ℤ) : ℤ⟦X⟧) = 4 := map_ofNat C 4
lemma c5' : (C (5 : ℤ) : ℤ⟦X⟧) = 5 := map_ofNat C 5

end OMA.P

open OMA.P

theorem OMA.solution : type_of% @OMA.S_oeis_a271480.main := by
  constructor
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have h := a_rec m
    rw [show m + 6 - 1 = m + 5 from rfl, show m + 6 - 2 = m + 4 from rfl,
      show m + 6 - 4 = m + 2 from rfl, show m + 6 - 5 = m + 1 from rfl,
      show m + 6 - 6 = m from rfl]
    exact h
  · have e : mk a * ((1 - X) ^ 5 * (1 + X) : PowerSeries ℤ) =
        mk a - C 4 * (X ^ 1 * mk a) + C 5 * (X ^ 2 * mk a) - C 5 * (X ^ 4 * mk a)
          + C 4 * (X ^ 5 * mk a) - X ^ 6 * mk a := by
      rw [c4', c5']
      ring
    have e' : (1 - 2 * X + X ^ 2 + 2 * X ^ 3 - X ^ 4 : PowerSeries ℤ) =
        X ^ 0 - C 2 * X ^ 1 + X ^ 2 + C 2 * X ^ 3 - X ^ 4 := by
      rw [c2']
      ring
    rw [e, e']
    have u0 : a 0 = 1 := by decide
    have u1 : a 1 = 2 := by decide
    have u2 : a 2 = 4 := by decide
    have u3 : a 3 = 8 := by decide
    have u4 : a 4 = 16 := by decide
    have u5 : a 5 = 30 := by decide
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mk, coeff_X_pow]
    rcases Nat.lt_or_ge n 6 with h | h
    · interval_cases n
      · rw [H1 _ 1 0 (by norm_num), H1 _ 2 0 (by norm_num), H1 _ 4 0 (by norm_num),
          H1 _ 5 0 (by norm_num), H1 _ 6 0 (by norm_num)]
        simp only [u0]
        norm_num
      · rw [H3 _ 1 1 0 rfl, H1 _ 2 1 (by norm_num), H1 _ 4 1 (by norm_num),
          H1 _ 5 1 (by norm_num), H1 _ 6 1 (by norm_num)]
        simp only [u0, u1]
        norm_num
      · rw [H3 _ 1 2 1 rfl, H3 _ 2 2 0 rfl, H1 _ 4 2 (by norm_num),
          H1 _ 5 2 (by norm_num), H1 _ 6 2 (by norm_num)]
        simp only [u0, u1, u2]
        norm_num
      · rw [H3 _ 1 3 2 rfl, H3 _ 2 3 1 rfl, H1 _ 4 3 (by norm_num),
          H1 _ 5 3 (by norm_num), H1 _ 6 3 (by norm_num)]
        simp only [u1, u2, u3]
        norm_num
      · rw [H3 _ 1 4 3 rfl, H3 _ 2 4 2 rfl, H3 _ 4 4 0 rfl,
          H1 _ 5 4 (by norm_num), H1 _ 6 4 (by norm_num)]
        simp only [u0, u2, u3, u4]
        norm_num
      · rw [H3 _ 1 5 4 rfl, H3 _ 2 5 3 rfl, H3 _ 4 5 1 rfl,
          H3 _ 5 5 0 rfl, H1 _ 6 5 (by norm_num)]
        simp only [u0, u1, u3, u4, u5]
        norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      rw [H3 _ 1 (m + 6) (m + 5) rfl, H3 _ 2 (m + 6) (m + 4) rfl, H3 _ 4 (m + 6) (m + 2) rfl,
        H3 _ 5 (m + 6) (m + 1) rfl, H3 _ 6 (m + 6) m rfl]
      simp only [show ¬ (m + 6 = 0) from by omega, show ¬ (m + 6 = 1) from by omega,
        show ¬ (m + 6 = 2) from by omega, show ¬ (m + 6 = 3) from by omega,
        show ¬ (m + 6 = 4) from by omega, if_false]
      have r := a_rec m
      linarith
