import OMAStatements.S_oeis_a350689
import Mathlib

namespace OMA.P350689

open OMA.S_oeis_a350689 Finset Polynomial

lemma floor_form (i j : ℕ) :
    ((⌊(((j : ℚ) + 1) - ((i : ℚ) + 1) + 1) / 2⌋ : ℤ) : ℚ)
      = ((j : ℚ) + 1) / 2 + 1 / 4 - ((i : ℚ) + 1) / 2 - (-1) ^ (i + 1) * (-1) ^ (j + 1) / 4 := by
  obtain ⟨s, rfl | rfl⟩ := Nat.even_or_odd' i <;> obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' j
  · have h : ⌊(((2 * t : ℕ) : ℚ) + 1 - (((2 * s : ℕ) : ℚ) + 1) + 1) / 2⌋ = (t : ℤ) - s := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [h]
    simp only [pow_succ, pow_mul]
    push_cast
    norm_num
    ring
  · have h : ⌊(((2 * t + 1 : ℕ) : ℚ) + 1 - (((2 * s : ℕ) : ℚ) + 1) + 1) / 2⌋ = (t : ℤ) - s + 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [h]
    simp only [pow_succ, pow_mul]
    push_cast
    norm_num
    ring
  · have h : ⌊(((2 * t : ℕ) : ℚ) + 1 - (((2 * s + 1 : ℕ) : ℚ) + 1) + 1) / 2⌋ = (t : ℤ) - s := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [h]
    simp only [pow_succ, pow_mul]
    push_cast
    norm_num
    ring
  · have h : ⌊(((2 * t + 1 : ℕ) : ℚ) + 1 - (((2 * s + 1 : ℕ) : ℚ) + 1) + 1) / 2⌋ = (t : ℤ) - s := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [h]
    simp only [pow_succ, pow_mul]
    push_cast
    norm_num
    ring

/-- First factor: columns `1`, `i`, `(-1)^i`. -/
def U (n : ℕ) : Matrix (Fin n) (Fin 3) ℚ := fun i b =>
  if b = 0 then 1 else if b = 1 then (i.val : ℚ) + 1 else (-1) ^ (i.val + 1)

/-- Second factor. -/
def V (n : ℕ) : Matrix (Fin 3) (Fin n) ℚ := fun b j =>
  if b = 0 then ((j.val : ℚ) + 1) / 2 + 1 / 4 else if b = 1 then -1 / 2 else -(-1) ^ (j.val + 1) / 4

lemma M_eq (n : ℕ) : M n = U n * V n := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [M, U, V]
  rw [floor_form]
  simp
  ring

lemma fin_sum (n : ℕ) (f : Fin n → ℚ) (F S : ℕ → ℚ) (hf : ∀ i : Fin n, f i = F i) (h0 : S 0 = 0)
    (hs : ∀ k, S (k + 1) = S k + F k) : ∑ i, f i = S n := by
  rw [Finset.sum_congr rfl (fun i _ => hf i), Fin.sum_univ_eq_sum_range F n]
  exact Finset.sum_range_induction F S h0 n (fun k _ => hs k)

lemma e00 (n : ℕ) : (V n * U n) 0 0 = (n : ℚ) * ((n : ℚ) + 2) / 4 := by
  rw [Matrix.mul_apply]
  exact fin_sum n _ (fun k => ((k : ℚ) + 1) / 2 + 1 / 4) (fun k => (k : ℚ) * ((k : ℚ) + 2) / 4)
    (fun i => by simp [U, V]) (by simp) (fun k => by push_cast; ring)

lemma e01 (n : ℕ) : (V n * U n) 0 1
    = (n : ℚ) * ((n : ℚ) + 1) * (2 * (n : ℚ) + 1) / 12 + (n : ℚ) * ((n : ℚ) + 1) / 8 := by
  rw [Matrix.mul_apply]
  exact fin_sum n _ (fun k => (((k : ℚ) + 1) / 2 + 1 / 4) * ((k : ℚ) + 1))
    (fun k => (k : ℚ) * ((k : ℚ) + 1) * (2 * (k : ℚ) + 1) / 12 + (k : ℚ) * ((k : ℚ) + 1) / 8)
    (fun i => by simp [U, V]) (by simp) (fun k => by push_cast; ring)

lemma e02 (n : ℕ) : (V n * U n) 0 2 = ((-1) ^ n * ((n : ℚ) + 1) - 1) / 4 := by
  rw [Matrix.mul_apply]
  exact fin_sum n _ (fun k => (((k : ℚ) + 1) / 2 + 1 / 4) * (-1) ^ (k + 1))
    (fun k => ((-1) ^ k * ((k : ℚ) + 1) - 1) / 4)
    (fun i => by simp [U, V]) (by simp) (fun k => by push_cast; ring)

lemma e10 (n : ℕ) : (V n * U n) 1 0 = -(n : ℚ) / 2 := by
  rw [Matrix.mul_apply]
  exact fin_sum n _ (fun _ => (-1 / 2 : ℚ)) (fun k => -(k : ℚ) / 2)
    (fun i => by simp [U, V]) (by simp) (fun k => by push_cast; ring)

lemma e11 (n : ℕ) : (V n * U n) 1 1 = -((n : ℚ) * ((n : ℚ) + 1)) / 4 := by
  rw [Matrix.mul_apply]
  exact fin_sum n _ (fun k => (-1 / 2 : ℚ) * ((k : ℚ) + 1)) (fun k => -((k : ℚ) * ((k : ℚ) + 1)) / 4)
    (fun i => by simp [U, V]) (by simp) (fun k => by push_cast; ring)

lemma e12 (n : ℕ) : (V n * U n) 1 2 = -((-1) ^ n - 1) / 4 := by
  rw [Matrix.mul_apply]
  exact fin_sum n _ (fun k => (-1 / 2 : ℚ) * (-1) ^ (k + 1)) (fun k => -((-1) ^ k - 1) / 4)
    (fun i => by simp [U, V]) (by simp) (fun k => by push_cast; ring)

lemma e20 (n : ℕ) : (V n * U n) 2 0 = -((-1) ^ n - 1) / 8 := by
  rw [Matrix.mul_apply]
  exact fin_sum n _ (fun k => -(-1 : ℚ) ^ (k + 1) / 4) (fun k => -((-1) ^ k - 1) / 8)
    (fun i => by simp [U, V]) (by simp) (fun k => by push_cast; ring)

lemma e21 (n : ℕ) : (V n * U n) 2 1 = -((-1) ^ n * (2 * (n : ℚ) + 1) - 1) / 16 := by
  rw [Matrix.mul_apply]
  exact fin_sum n _ (fun k => -(-1 : ℚ) ^ (k + 1) / 4 * ((k : ℚ) + 1))
    (fun k => -((-1) ^ k * (2 * (k : ℚ) + 1) - 1) / 16)
    (fun i => by simp [U, V]) (by simp) (fun k => by push_cast; ring)

lemma e22 (n : ℕ) : (V n * U n) 2 2 = -(n : ℚ) / 4 := by
  rw [Matrix.mul_apply]
  refine fin_sum n _ (fun _ => (-1 / 4 : ℚ)) (fun k => -(k : ℚ) / 4)
    (fun i => ?_) (by simp) (fun k => by push_cast; ring)
  have h : ((-1 : ℚ) ^ (i.val + 1)) ^ 2 = 1 := by
    rw [← pow_mul]
    exact Even.neg_one_pow ⟨i.val + 1, by ring⟩
  simp only [U, V]
  simp
  linear_combination (-1 / 4 : ℚ) * h

lemma det_VU (n : ℕ) : (V n * U n).det = -a n := by
  have hε : ((-1 : ℚ) ^ n) ^ 2 = 1 := by
    rw [← pow_mul]
    exact Even.neg_one_pow ⟨n, by ring⟩
  rw [Matrix.det_fin_three, e00, e01, e02, e10, e11, e12, e20, e21, e22]
  unfold a
  linear_combination ((n : ℚ) * (2 * (n : ℚ) - 1) * (2 * (n : ℚ) + 1) / 768) * hε

lemma coeff_eq (n c : ℕ) :
    (M n).charpoly.coeff c = if n ≤ c + 3 then (V n * U n).charpoly.coeff (c + 3 - n) else 0 := by
  have h := Matrix.charpoly_mul_comm' (U n) (V n)
  rw [← M_eq] at h
  simp only [Fintype.card_fin] at h
  have h2 := congrArg (fun p : ℚ[X] => p.coeff (c + 3)) h
  simp only [Polynomial.coeff_X_pow_mul'] at h2
  exact h2

lemma a_nonneg (n : ℕ) (hn : 2 ≤ n) : 0 ≤ a n := by
  have h2 : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  rcases neg_one_pow_eq_or ℚ n with hε | hε
  · have e : a n = (n : ℚ) ^ 3 * ((n : ℚ) ^ 2 - 4) / 192 := by
      unfold a
      rw [hε]
      ring
    rw [e]
    exact div_nonneg (mul_nonneg (by positivity) (by nlinarith)) (by norm_num)
  · have e : a n = (n : ℚ) * ((n : ℚ) ^ 2 - 1) ^ 2 / 192 := by
      unfold a
      rw [hε]
      ring
    rw [e]
    positivity

end OMA.P350689

theorem OMA.solution : type_of% @OMA.S_oeis_a350689.main := by
  intro n hn
  constructor
  · unfold OMA.S_oeis_a350689.extTrace
    by_cases h3 : 3 ≤ n
    · rw [if_pos h3, OMA.P350689.coeff_eq n (n - 3)]
      have e1 : n ≤ n - 3 + 3 := by omega
      have e2 : n - 3 + 3 - n = 0 := by omega
      rw [if_pos e1, e2]
      have hd := Matrix.det_eq_sign_charpoly_coeff (OMA.P350689.V n * OMA.P350689.U n)
      rw [OMA.P350689.det_VU, Fintype.card_fin] at hd
      have hc : (OMA.P350689.V n * OMA.P350689.U n).charpoly.coeff 0 = OMA.S_oeis_a350689.a n := by
        linear_combination hd
      rw [hc]
      have hnn := OMA.P350689.a_nonneg n (by omega)
      rw [show ((-1 : ℚ) ^ 3 * OMA.S_oeis_a350689.a n) = -OMA.S_oeis_a350689.a n by ring, abs_neg,
        abs_of_nonneg hnn]
    · have hn2 : n = 2 := by omega
      subst hn2
      rw [if_neg (by norm_num)]
      unfold OMA.S_oeis_a350689.a
      norm_num
  · intro k hk
    unfold OMA.S_oeis_a350689.extTrace
    by_cases hkn : k ≤ n
    · rw [if_pos hkn, OMA.P350689.coeff_eq n (n - k)]
      have e1 : ¬ (n ≤ n - k + 3) := by omega
      rw [if_neg e1, mul_zero]
    · rw [if_neg hkn]
