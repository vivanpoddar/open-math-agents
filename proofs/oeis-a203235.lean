import OMAStatements.S_oeis_a203235
import Mathlib

namespace OMA.P203235

open OMA.S_oeis_a203235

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
lemma window (n : ℕ) : b (n + 4) = 3 * b n + 10 * p n ∧ p (n + 4) = 3 * p n := by
  have hlt : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases hr : n % 4
  · -- n = 0 mod 4
    have x0 : x (n) = 1 := by
      have hm : (n) % 4 = 0 := by omega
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
    have x1 : x (n + 1) = 1 := by
      have hm : (n + 1) % 4 = 1 := by omega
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
    have x2 : x (n + 2) = 1 := by
      have hm : (n + 2) % 4 = 2 := by omega
      unfold x digit
      simp [hm]
    have hb2 : b (n + 3) = p (n + 2) + 1 * b (n + 2) := by
      have h := b_succ (n + 2)
      rw [x2] at h
      exact h
    have hp2 : p (n + 3) = 1 * p (n + 2) := by
      have h := p_succ (n + 2)
      rw [x2] at h
      exact h
    have x3 : x (n + 3) = 3 := by
      have hm : (n + 3) % 4 = 3 := by omega
      unfold x digit
      simp [hm]
    have hb3 : b (n + 4) = p (n + 3) + 3 * b (n + 3) := by
      have h := b_succ (n + 3)
      rw [x3] at h
      exact h
    have hp3 : p (n + 4) = 3 * p (n + 3) := by
      have h := p_succ (n + 3)
      rw [x3] at h
      exact h
    constructor <;> linarith
  · -- n = 1 mod 4
    have x0 : x (n) = 1 := by
      have hm : (n) % 4 = 1 := by omega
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
    have x1 : x (n + 1) = 1 := by
      have hm : (n + 1) % 4 = 2 := by omega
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
    have x2 : x (n + 2) = 3 := by
      have hm : (n + 2) % 4 = 3 := by omega
      unfold x digit
      simp [hm]
    have hb2 : b (n + 3) = p (n + 2) + 3 * b (n + 2) := by
      have h := b_succ (n + 2)
      rw [x2] at h
      exact h
    have hp2 : p (n + 3) = 3 * p (n + 2) := by
      have h := p_succ (n + 2)
      rw [x2] at h
      exact h
    have x3 : x (n + 3) = 1 := by
      have hm : (n + 3) % 4 = 0 := by omega
      unfold x digit
      simp [hm]
    have hb3 : b (n + 4) = p (n + 3) + 1 * b (n + 3) := by
      have h := b_succ (n + 3)
      rw [x3] at h
      exact h
    have hp3 : p (n + 4) = 1 * p (n + 3) := by
      have h := p_succ (n + 3)
      rw [x3] at h
      exact h
    constructor <;> linarith
  · -- n = 2 mod 4
    have x0 : x (n) = 1 := by
      have hm : (n) % 4 = 2 := by omega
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
      have hm : (n + 1) % 4 = 3 := by omega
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
    have x2 : x (n + 2) = 1 := by
      have hm : (n + 2) % 4 = 0 := by omega
      unfold x digit
      simp [hm]
    have hb2 : b (n + 3) = p (n + 2) + 1 * b (n + 2) := by
      have h := b_succ (n + 2)
      rw [x2] at h
      exact h
    have hp2 : p (n + 3) = 1 * p (n + 2) := by
      have h := p_succ (n + 2)
      rw [x2] at h
      exact h
    have x3 : x (n + 3) = 1 := by
      have hm : (n + 3) % 4 = 1 := by omega
      unfold x digit
      simp [hm]
    have hb3 : b (n + 4) = p (n + 3) + 1 * b (n + 3) := by
      have h := b_succ (n + 3)
      rw [x3] at h
      exact h
    have hp3 : p (n + 4) = 1 * p (n + 3) := by
      have h := p_succ (n + 3)
      rw [x3] at h
      exact h
    constructor <;> linarith
  · -- n = 3 mod 4
    have x0 : x (n) = 3 := by
      have hm : (n) % 4 = 3 := by omega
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
      have hm : (n + 1) % 4 = 0 := by omega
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
    have x2 : x (n + 2) = 1 := by
      have hm : (n + 2) % 4 = 1 := by omega
      unfold x digit
      simp [hm]
    have hb2 : b (n + 3) = p (n + 2) + 1 * b (n + 2) := by
      have h := b_succ (n + 2)
      rw [x2] at h
      exact h
    have hp2 : p (n + 3) = 1 * p (n + 2) := by
      have h := p_succ (n + 2)
      rw [x2] at h
      exact h
    have x3 : x (n + 3) = 1 := by
      have hm : (n + 3) % 4 = 2 := by omega
      unfold x digit
      simp [hm]
    have hb3 : b (n + 4) = p (n + 3) + 1 * b (n + 3) := by
      have h := b_succ (n + 3)
      rw [x3] at h
      exact h
    have hp3 : p (n + 4) = 1 * p (n + 3) := by
      have h := p_succ (n + 3)
      rw [x3] at h
      exact h
    constructor <;> linarith

lemma rec_b (n : ℕ) : b (n + 8) = 6 * b (n + 4) - 9 * b n := by
  have h1 := window n
  have h2 := window (n + 4)
  have e : n + 4 + 4 = n + 8 := by omega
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
lemma vp1 : p 1 = 1 := by
  have h := p_succ 0
  rw [vp0] at h
  rw [h]
  norm_num [x, digit]
lemma vb2 : b 2 = 2 := by
  have h := b_succ 1
  rw [vb1, vp1] at h
  rw [h]
  norm_num [x, digit]
lemma vp2 : p 2 = 1 := by
  have h := p_succ 1
  rw [vp1] at h
  rw [h]
  norm_num [x, digit]
lemma vb3 : b 3 = 3 := by
  have h := b_succ 2
  rw [vb2, vp2] at h
  rw [h]
  norm_num [x, digit]
lemma vp3 : p 3 = 1 := by
  have h := p_succ 2
  rw [vp2] at h
  rw [h]
  norm_num [x, digit]
lemma vb4 : b 4 = 10 := by
  have h := b_succ 3
  rw [vb3, vp3] at h
  rw [h]
  norm_num [x, digit]
lemma vp4 : p 4 = 3 := by
  have h := p_succ 3
  rw [vp3] at h
  rw [h]
  norm_num [x, digit]
lemma vb5 : b 5 = 13 := by
  have h := b_succ 4
  rw [vb4, vp4] at h
  rw [h]
  norm_num [x, digit]
lemma vp5 : p 5 = 3 := by
  have h := p_succ 4
  rw [vp4] at h
  rw [h]
  norm_num [x, digit]
lemma vb6 : b 6 = 16 := by
  have h := b_succ 5
  rw [vb5, vp5] at h
  rw [h]
  norm_num [x, digit]
lemma vp6 : p 6 = 3 := by
  have h := p_succ 5
  rw [vp5] at h
  rw [h]
  norm_num [x, digit]
lemma vb7 : b 7 = 19 := by
  have h := b_succ 6
  rw [vb6, vp6] at h
  rw [h]
  norm_num [x, digit]
lemma vp7 : p 7 = 3 := by
  have h := p_succ 6
  rw [vp6] at h
  rw [h]
  norm_num [x, digit]
lemma vb8 : b 8 = 60 := by
  have h := b_succ 7
  rw [vb7, vp7] at h
  rw [h]
  norm_num [x, digit]
lemma vp8 : p 8 = 9 := by
  have h := p_succ 7
  rw [vp7] at h
  rw [h]
  norm_num [x, digit]
lemma va1 : a 1 = 1 := vb1
lemma va2 : a 2 = 2 := vb2
lemma va3 : a 3 = 3 := vb3
lemma va4 : a 4 = 10 := vb4
lemma va5 : a 5 = 13 := vb5
lemma va6 : a 6 = 16 := vb6
lemma va7 : a 7 = 19 := vb7
lemma va8 : a 8 = 60 := vb8

lemma va0 : a 0 = 0 := rfl

end OMA.P203235

theorem OMA.solution : type_of% @OMA.S_oeis_a203235.main := by
  have part1 : ∀ n : ℕ, 8 < n → OMA.S_oeis_a203235.a n
      = 6 * OMA.S_oeis_a203235.a (n - 4) - 9 * OMA.S_oeis_a203235.a (n - 8) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    have h := OMA.P203235.rec_b (m + 1)
    rw [show m + 9 - 4 = m + 1 + 4 from by omega, show m + 9 - 8 = m + 1 from by omega,
      show m + 9 = m + 1 + 8 from by omega,
      OMA.P203235.a_eq_b, OMA.P203235.a_eq_b, OMA.P203235.a_eq_b]
    exact h
  refine ⟨part1, ?_⟩
  have key : PowerSeries.mk OMA.S_oeis_a203235.a
      - PowerSeries.C (6 : ℤ) * (PowerSeries.mk OMA.S_oeis_a203235.a * PowerSeries.X ^ 4)
      + PowerSeries.C (9 : ℤ) * (PowerSeries.mk OMA.S_oeis_a203235.a * PowerSeries.X ^ 8)
      - (PowerSeries.X ^ 1 * PowerSeries.C (1 : ℤ) + PowerSeries.X ^ 2 * PowerSeries.C (2 : ℤ) + PowerSeries.X ^ 3 * PowerSeries.C (3 : ℤ) + PowerSeries.X ^ 4 * PowerSeries.C (10 : ℤ) + PowerSeries.X ^ 5 * PowerSeries.C (7 : ℤ) + PowerSeries.X ^ 6 * PowerSeries.C (4 : ℤ) + PowerSeries.X ^ 7 * PowerSeries.C (1 : ℤ)) = 0 := by
    ext n
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
      PowerSeries.coeff_mk, PowerSeries.coeff_mul_C, PowerSeries.coeff_X_pow, PowerSeries.coeff_X,
      PowerSeries.coeff_C, map_zero]
    rcases Nat.lt_or_ge n 9 with hlt | hge
    · interval_cases n <;> norm_num [OMA.P203235.va0, OMA.P203235.va1, OMA.P203235.va2, OMA.P203235.va3, OMA.P203235.va4, OMA.P203235.va5, OMA.P203235.va6, OMA.P203235.va7, OMA.P203235.va8]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
      have h := part1 (m + 9) (by omega)
      have z1 : ¬ (m + 9 = 1) := by omega
      have z2 : ¬ (m + 9 = 2) := by omega
      have z3 : ¬ (m + 9 = 3) := by omega
      have z4 : ¬ (m + 9 = 4) := by omega
      have z5 : ¬ (m + 9 = 5) := by omega
      have z6 : ¬ (m + 9 = 6) := by omega
      have z7 : ¬ (m + 9 = 7) := by omega
      have w1 : 4 ≤ m + 9 := by omega
      have w2 : 8 ≤ m + 9 := by omega
      simp only [z1, z2, z3, z4, z5, z6, z7, w1, w2, if_true, if_false, zero_mul, mul_zero, add_zero, sub_zero]
      linear_combination h
  simp only [map_ofNat, map_one] at key ⊢
  linear_combination key
