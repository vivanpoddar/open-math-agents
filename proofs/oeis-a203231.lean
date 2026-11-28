import OMAStatements.S_oeis_a203231
import Mathlib

namespace OMA.P203231

open OMA.S_oeis_a203231

/-- The repeating sequence. -/
def x (i : ℕ) : ℤ := digit i

/-- The product of the first n terms. -/
def p (n : ℕ) : ℤ := (products n).1

/-- The sum of the products omitting one factor. -/
def b (n : ℕ) : ℤ := (products n).2

lemma a_eq_b (n : ℕ) : a n = b n := rfl

lemma b_zero : b 0 = 0 := rfl

lemma p_zero : p 0 = 1 := rfl

lemma b_succ (n : ℕ) : b (n + 1) = p n + x n * b n := by
  unfold b p x
  rcases h : products n with ⟨u, v⟩
  simp [products, h]
  ring

lemma p_succ (n : ℕ) : p (n + 1) = x n * p n := by
  unfold p x
  rcases h : products n with ⟨u, v⟩
  simp [products, h]
  ring

/-- Advancing by one period. -/
lemma window (n : ℕ) : b (n + 2) = 3 * b n + 4 * p n ∧ p (n + 2) = 3 * p n := by
  have hlt : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
  interval_cases hr : n % 2
  · -- n = 0 mod 2
    have x0 : x (n) = 3 := by
      have hm : (n) % 2 = 0 := by omega
      unfold x digit
      simp [hm]
    have hb0 : b (n + 1) = p (n) + 3 * b (n) := by
      have h := b_succ (n)
      rw [x0] at h
      exact h
    have hp0 : p (n + 1) = 3 * p (n) := by
      have h := p_succ (n)
      rw [x0] at h
      exact h
    have x1 : x (n + 1) = 1 := by
      have hm : (n + 1) % 2 = 1 := by omega
      unfold x digit
      simp [hm]
    have hb1 : b (n + 2) = p (n + 1) + 1 * b (n + 1) := by
      have h := b_succ (n + 1)
      rw [x1] at h
      exact h
    have hp1 : p (n + 2) = 1 * p (n + 1) := by
      have h := p_succ (n + 1)
      rw [x1] at h
      exact h
    constructor <;> linarith
  · -- n = 1 mod 2
    have x0 : x (n) = 1 := by
      have hm : (n) % 2 = 1 := by omega
      unfold x digit
      simp [hm]
    have hb0 : b (n + 1) = p (n) + 1 * b (n) := by
      have h := b_succ (n)
      rw [x0] at h
      exact h
    have hp0 : p (n + 1) = 1 * p (n) := by
      have h := p_succ (n)
      rw [x0] at h
      exact h
    have x1 : x (n + 1) = 3 := by
      have hm : (n + 1) % 2 = 0 := by omega
      unfold x digit
      simp [hm]
    have hb1 : b (n + 2) = p (n + 1) + 3 * b (n + 1) := by
      have h := b_succ (n + 1)
      rw [x1] at h
      exact h
    have hp1 : p (n + 2) = 3 * p (n + 1) := by
      have h := p_succ (n + 1)
      rw [x1] at h
      exact h
    constructor <;> linarith

lemma rec_b (n : ℕ) : b (n + 4) = 6 * b (n + 2) - 9 * b n := by
  have h1 := window n
  have h2 := window (n + 2)
  have e : n + 2 + 2 = n + 4 := by omega
  rw [e] at h2
  obtain ⟨h1a, h1p⟩ := h1
  obtain ⟨h2a, h2p⟩ := h2
  linarith

lemma vb0 : b 0 = 0 := b_zero
lemma vp0 : p 0 = 1 := p_zero
lemma vb1 : b 1 = 1 := by
  have h := b_succ 0
  rw [vb0, vp0] at h
  rw [h]
  norm_num [x, digit]
lemma vp1 : p 1 = 3 := by
  have h := p_succ 0
  rw [vp0] at h
  rw [h]
  norm_num [x, digit]
lemma vb2 : b 2 = 4 := by
  have h := b_succ 1
  rw [vb1, vp1] at h
  rw [h]
  norm_num [x, digit]
lemma vp2 : p 2 = 3 := by
  have h := p_succ 1
  rw [vp1] at h
  rw [h]
  norm_num [x, digit]
lemma vb3 : b 3 = 15 := by
  have h := b_succ 2
  rw [vb2, vp2] at h
  rw [h]
  norm_num [x, digit]
lemma vp3 : p 3 = 9 := by
  have h := p_succ 2
  rw [vp2] at h
  rw [h]
  norm_num [x, digit]
lemma vb4 : b 4 = 24 := by
  have h := b_succ 3
  rw [vb3, vp3] at h
  rw [h]
  norm_num [x, digit]
lemma vp4 : p 4 = 9 := by
  have h := p_succ 3
  rw [vp3] at h
  rw [h]
  norm_num [x, digit]
lemma va1 : a 1 = 1 := vb1
lemma va2 : a 2 = 4 := vb2
lemma va3 : a 3 = 15 := vb3
lemma va4 : a 4 = 24 := vb4

lemma va0 : a 0 = 0 := rfl

end OMA.P203231

theorem OMA.solution : type_of% @OMA.S_oeis_a203231.main := by
  have part1 : ∀ n : ℕ, 4 < n → OMA.S_oeis_a203231.a n
      = 6 * OMA.S_oeis_a203231.a (n - 2) - 9 * OMA.S_oeis_a203231.a (n - 4) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have h := OMA.P203231.rec_b (m + 1)
    rw [show m + 5 - 2 = m + 1 + 2 from by omega, show m + 5 - 4 = m + 1 from by omega,
      show m + 5 = m + 1 + 4 from by omega,
      OMA.P203231.a_eq_b, OMA.P203231.a_eq_b, OMA.P203231.a_eq_b]
    exact h
  refine ⟨part1, ?_⟩
  have key : PowerSeries.mk OMA.S_oeis_a203231.a
      - PowerSeries.C (6 : ℤ) * (PowerSeries.mk OMA.S_oeis_a203231.a * PowerSeries.X ^ 2)
      + PowerSeries.C (9 : ℤ) * (PowerSeries.mk OMA.S_oeis_a203231.a * PowerSeries.X ^ 4)
      - (PowerSeries.X ^ 1 * PowerSeries.C (1 : ℤ) + PowerSeries.X ^ 2 * PowerSeries.C (4 : ℤ) + PowerSeries.X ^ 3 * PowerSeries.C (9 : ℤ)) = 0 := by
    ext n
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
      PowerSeries.coeff_mk, PowerSeries.coeff_mul_C, PowerSeries.coeff_X_pow, PowerSeries.coeff_X,
      PowerSeries.coeff_C, map_zero]
    rcases Nat.lt_or_ge n 5 with hlt | hge
    · interval_cases n <;> norm_num [OMA.P203231.va0, OMA.P203231.va1, OMA.P203231.va2, OMA.P203231.va3, OMA.P203231.va4]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      have h := part1 (m + 5) (by omega)
      have z1 : ¬ (m + 5 = 1) := by omega
      have z2 : ¬ (m + 5 = 2) := by omega
      have z3 : ¬ (m + 5 = 3) := by omega
      have w1 : 2 ≤ m + 5 := by omega
      have w2 : 4 ≤ m + 5 := by omega
      simp only [z1, z2, z3, w1, w2, if_true, if_false, zero_mul, mul_zero, add_zero, sub_zero]
      linear_combination h
  simp only [map_ofNat, map_one] at key ⊢
  linear_combination key
