import OMAStatements.S_oeis_a230370
import Mathlib

open PowerSeries OMA.S_oeis_a230370 in
theorem OMA.solution : type_of% @OMA.S_oeis_a230370.main := by
  have hd2o : ∀ k : ℕ, d2 (2 * k + 5) = (k : ℤ) + 4 := by
    intro k
    unfold d2
    rw [if_neg (by omega), show (2 * k + 5 + 3) / 2 = k + 4 by omega]
    push_cast; ring
  have hd2e : ∀ k : ℕ, d2 (2 * k + 6) = 2 - ((k : ℤ) + 3) := by
    intro k
    unfold d2
    rw [if_pos (by omega), show (2 * k + 6) / 2 = k + 3 by omega]
    push_cast; ring
  have hd1s : ∀ m, d1 (m + 4) = d1 (m + 3) + d2 (m + 4) := fun m => rfl
  have hps : ∀ m, prog (m + 3) = prog (m + 2) + d1 (m + 3) := fun m => rfl
  have hd1 : ∀ k : ℕ, d1 (2 * k + 3) = 4 * (k : ℤ) + 3 ∧ d1 (2 * k + 4) = 3 * (k : ℤ) + 3 := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      have A : d1 (2 * (k + 1) + 3) = d1 (2 * k + 4) + d2 (2 * k + 5) := hd1s (2 * k + 1)
      have B : d1 (2 * (k + 1) + 4) = d1 (2 * (k + 1) + 3) + d2 (2 * k + 6) := hd1s (2 * k + 2)
      have A' : d1 (2 * (k + 1) + 3) = 4 * ((k + 1 : ℕ) : ℤ) + 3 := by
        rw [A, ih.2, hd2o]; push_cast; ring
      refine ⟨A', ?_⟩
      rw [B, A', hd2e]; push_cast; ring
  have hprog : ∀ k : ℕ, 2 * prog (2 * k + 1) = 7 * (k : ℤ) ^ 2 - k ∧
      2 * prog (2 * k + 2) = 7 * ((k : ℤ) + 1) ^ 2 - 9 * ((k : ℤ) + 1) + 2 := by
    intro k
    induction k with
    | zero => refine ⟨?_, ?_⟩ <;> norm_num [prog]
    | succ k ih =>
      have A : prog (2 * (k + 1) + 1) = prog (2 * k + 2) + d1 (2 * k + 3) := hps (2 * k)
      have B : prog (2 * (k + 1) + 2) = prog (2 * (k + 1) + 1) + d1 (2 * k + 4) := hps (2 * k + 1)
      have A' : 2 * prog (2 * (k + 1) + 1) = 7 * ((k + 1 : ℕ) : ℤ) ^ 2 - ((k + 1 : ℕ) : ℤ) := by
        rw [A, mul_add, ih.2, (hd1 k).1]; push_cast; ring
      refine ⟨A', ?_⟩
      rw [B, mul_add, A', (hd1 k).2]; push_cast; ring
  have hP : ∀ m k : ℕ, m = 2 * k + 1 → 2 * prog m = 7 * (k : ℤ) ^ 2 - k := by
    intro m k h; subst h; exact (hprog k).1
  have hQ : ∀ m k : ℕ, m = 2 * k + 2 →
      2 * prog m = 7 * ((k : ℤ) + 1) ^ 2 - 9 * ((k : ℤ) + 1) + 2 := by
    intro m k h; subst h; exact (hprog k).2
  have recp : ∀ j : ℕ,
      prog (2 * j + 13) = prog (2 * j + 12) + 2 * prog (2 * j + 11) - 2 * prog (2 * j + 10) -
        prog (2 * j + 9) + prog (2 * j + 8) ∧
      prog (2 * j + 14) = prog (2 * j + 13) + 2 * prog (2 * j + 12) - 2 * prog (2 * j + 11) -
        prog (2 * j + 10) + prog (2 * j + 9) := by
    intro j
    have e14 := hQ (2 * j + 14) (j + 6) (by omega)
    have e13 := hP (2 * j + 13) (j + 6) (by omega)
    have e12 := hQ (2 * j + 12) (j + 5) (by omega)
    have e11 := hP (2 * j + 11) (j + 5) (by omega)
    have e10 := hQ (2 * j + 10) (j + 4) (by omega)
    have e9 := hP (2 * j + 9) (j + 4) (by omega)
    have e8 := hQ (2 * j + 8) (j + 3) (by omega)
    push_cast at e14 e13 e12 e11 e10 e9 e8
    constructor <;> linarith
  have ha : ∀ m, 7 ≤ m → a m = prog (m + 1) := by
    intro m hm; simp [a, show ¬ m ≤ 6 by omega]
  have hrec : ∀ n : ℕ, a (n + 12) = a (n + 11) + 2 * a (n + 10) - 2 * a (n + 9) - a (n + 8) +
      a (n + 7) := by
    intro n
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
    · have h12 : a (2 * j + 12) = prog (2 * j + 13) := ha _ (by omega)
      have h11 : a (2 * j + 11) = prog (2 * j + 12) := ha _ (by omega)
      have h10 : a (2 * j + 10) = prog (2 * j + 11) := ha _ (by omega)
      have h9 : a (2 * j + 9) = prog (2 * j + 10) := ha _ (by omega)
      have h8 : a (2 * j + 8) = prog (2 * j + 9) := ha _ (by omega)
      have h7 : a (2 * j + 7) = prog (2 * j + 8) := ha _ (by omega)
      rw [h12, h11, h10, h9, h8, h7]
      exact (recp j).1
    · have h12 : a (2 * j + 1 + 12) = prog (2 * j + 14) := ha _ (by omega)
      have h11 : a (2 * j + 1 + 11) = prog (2 * j + 13) := ha _ (by omega)
      have h10 : a (2 * j + 1 + 10) = prog (2 * j + 12) := ha _ (by omega)
      have h9 : a (2 * j + 1 + 9) = prog (2 * j + 11) := ha _ (by omega)
      have h8 : a (2 * j + 1 + 8) = prog (2 * j + 10) := ha _ (by omega)
      have h7 : a (2 * j + 1 + 7) = prog (2 * j + 9) := ha _ (by omega)
      rw [h12, h11, h10, h9, h8, h7]
      exact (recp j).2
  have hQ' : ((1 - X) * (1 - X ^ 2) ^ 2 : PowerSeries ℤ) =
      1 - X ^ 1 - X ^ 2 - X ^ 2 + X ^ 3 + X ^ 3 + X ^ 4 - X ^ 5 := by ring
  have hP' : (X ^ 3 * (11 * X ^ 8 - 5 * X ^ 7 - 21 * X ^ 6 + 6 * X ^ 5 + 9 * X ^ 4 + X ^ 2 +
      3 * X + 3) : PowerSeries ℤ) =
      C 3 * X ^ 3 + C 3 * X ^ 4 + C 1 * X ^ 5 + C 9 * X ^ 7 + C 6 * X ^ 8 - C 21 * X ^ 9 -
        C 5 * X ^ 10 + C 11 * X ^ 11 := by
    simp only [map_ofNat, map_one]; ring
  rw [hQ', hP']
  ext m
  simp only [map_sub, map_add, coeff_C_mul_X_pow]
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, coeff_mul_X_pow', coeff_mk, coeff_one]
  rcases lt_or_ge m 12 with hm | hm
  · interval_cases m <;> decide
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 12 := ⟨m - 12, by omega⟩
    simp only [show n + 12 - 1 = n + 11 by omega, show n + 12 - 2 = n + 10 by omega,
      show n + 12 - 3 = n + 9 by omega, show n + 12 - 4 = n + 8 by omega,
      show n + 12 - 5 = n + 7 by omega, show 1 ≤ n + 12 by omega, show 2 ≤ n + 12 by omega,
      show 3 ≤ n + 12 by omega, show 4 ≤ n + 12 by omega, show 5 ≤ n + 12 by omega,
      show n + 12 ≠ 0 by omega, show n + 12 ≠ 3 by omega, show n + 12 ≠ 4 by omega,
      show n + 12 ≠ 5 by omega, show n + 12 ≠ 7 by omega, show n + 12 ≠ 8 by omega,
      show n + 12 ≠ 9 by omega, show n + 12 ≠ 10 by omega, show n + 12 ≠ 11 by omega,
      if_true, if_false]
    rw [hrec n]
    ring
