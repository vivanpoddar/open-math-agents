import OMAStatements.S_oeis_a127905
import Mathlib

open OMA.S_oeis_a127905 Polynomial

namespace OMA.P

/-- coefficients of the powers of the polynomial -/
noncomputable def c (m j : ℕ) : ℤ := ((1 + X + X ^ 3 : ℤ[X]) ^ m).coeff j

lemma cBk (m k : ℕ) : c (m + 1) k = c m k + (if 1 ≤ k then c m (k - 1) else 0) + (if 3 ≤ k then c m (k - 3) else 0) := by
  unfold c
  have e : (1 + X + X ^ 3 : ℤ[X]) ^ (m + 1) = (1 + X + X ^ 3 : ℤ[X]) ^ m + (1 + X + X ^ 3 : ℤ[X]) ^ m * X ^ 1 + (1 + X + X ^ 3 : ℤ[X]) ^ m * X ^ 3 := by
    rw [pow_succ]
    ring
  rw [e]
  simp only [coeff_add, coeff_mul_X_pow']

lemma coeff_theta (p : ℤ[X]) (k : ℕ) : (X * derivative p).coeff k = (k : ℤ) * p.coeff k := by
  rcases k with _ | k
  · simp
  · rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

lemma hd (m : ℕ) : ∀ Q : ℤ[X], Q = (1 + X + X ^ 3 : ℤ[X]) ^ m →
    X * derivative Q + X * derivative Q * X ^ 1 + X * derivative Q * X ^ 3
      = C (m : ℤ) * (Q * X ^ 1 + C 3 * (Q * X ^ 3)) := by
  intro Q hQ
  subst hQ
  rcases m with _ | k
  · simp
  · have hp : derivative (1 + X + X ^ 3 : ℤ[X]) = 1 + C 3 * X ^ 2 := by
      simp only [derivative_add, derivative_one, derivative_X, derivative_X_pow, zero_add, map_ofNat]
      norm_num
    rw [derivative_pow, hp]
    simp only [Nat.add_sub_cancel, map_ofNat]
    push_cast
    ring

lemma cAk (m k : ℕ) : (k : ℤ) * c m k + (if 1 ≤ k then ((k - 1 : ℕ) : ℤ) * c m (k - 1) else 0) + (if 3 ≤ k then ((k - 3 : ℕ) : ℤ) * c m (k - 3) else 0)
    = (m : ℤ) * ((if 1 ≤ k then c m (k - 1) else 0) + 3 * (if 3 ≤ k then c m (k - 3) else 0)) := by
  have h := congrArg (fun p : ℤ[X] => p.coeff k) (hd m _ rfl)
  simp only [coeff_add, coeff_C_mul, coeff_mul_X_pow', coeff_theta] at h
  unfold c
  split_ifs at h ⊢ <;> simp_all <;> linarith

/-- coefficients with integer index (zero for negative index) -/
noncomputable def cz (m : ℕ) (j : ℤ) : ℤ := if 0 ≤ j then c m j.toNat else 0

lemma cz_nat (m j : ℕ) : cz m (j : ℤ) = c m j := by simp [cz]

lemma cz_neg (m : ℕ) (j : ℤ) (h : j < 0) : cz m j = 0 := by simp [cz, not_le.mpr h]

lemma cz_e (m k : ℕ) (j : ℤ) (h : j = k) : cz m j = c m k := by
  subst h
  exact cz_nat m k

lemma cz_shift (m k i : ℕ) (z : ℤ) (hz : z = (k : ℤ) - i) :
    cz m z = if i ≤ k then c m (k - i) else 0 := by
  split_ifs with h
  · exact cz_e m (k - i) z (by rw [hz]; push_cast [Nat.cast_sub h]; ring)
  · exact cz_neg _ _ (by omega)

lemma cz_shift_mul (m k i : ℕ) (z : ℤ) (hz : z = (k : ℤ) - i) :
    z * cz m z = if i ≤ k then ((k - i : ℕ) : ℤ) * c m (k - i) else 0 := by
  split_ifs with h
  · rw [cz_e m (k - i) z (by rw [hz]; push_cast [Nat.cast_sub h]; ring), hz]
    push_cast [Nat.cast_sub h]
    ring
  · rw [cz_neg _ _ (by omega)]
    ring

lemma zB (L : ℕ) (j : ℤ) : cz (L + 1) j = cz L j + cz L (j - 1) + cz L (j - 3) := by
  rcases lt_or_ge j 0 with h | h
  · rw [cz_neg _ _ h, cz_neg _ _ h, cz_neg _ _ (by omega), cz_neg _ _ (by omega)]
    ring
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [cz_nat, cz_nat, cz_shift L k 1 ((k : ℤ) - 1) (by push_cast; ring), cz_shift L k 3 ((k : ℤ) - 3) (by push_cast; ring)]
    exact cBk L k

lemma zA (L : ℕ) (j : ℤ) : j * cz L j + (j - 1) * cz L (j - 1) + (j - 3) * cz L (j - 3)
    = (L : ℤ) * (cz L (j - 1) + 3 * cz L (j - 3)) := by
  rcases lt_or_ge j 0 with h | h
  · rw [cz_neg _ _ h, cz_neg _ _ (by omega), cz_neg _ _ (by omega)]
    ring
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [cz_nat, cz_shift_mul L k 1 ((k : ℤ) - 1) (by push_cast; ring), cz_shift_mul L k 3 ((k : ℤ) - 3) (by push_cast; ring), cz_shift L k 1 ((k : ℤ) - 1) (by push_cast; ring), cz_shift L k 3 ((k : ℤ) - 3) (by push_cast; ring)]
    exact cAk L k

lemma zB' (L L' : ℕ) (j j1 j3 : ℤ) (hL : L' = L + 1) (h1 : j1 = j - 1) (h3 : j3 = j - 3) :
    cz L' j = cz L j + cz L j1 + cz L j3 := by
  subst hL h1 h3
  exact zB L j

lemma zA' (L : ℕ) (Lz j j1 j3 : ℤ) (hL : Lz = L) (h1 : j1 = j - 1) (h3 : j3 = j - 3) :
    j * cz L j + j1 * cz L j1 + j3 * cz L j3 = Lz * (cz L j1 + 3 * cz L j3) := by
  subst hL h1 h3
  exact zA L j

lemma a_eq (n : ℕ) : a n = cz n ((n : ℤ) - 1) := by
  unfold a
  rcases n with _ | k
  · rw [if_pos rfl, cz_neg _ _ (by norm_num)]
  · rw [if_neg (by omega), cz_e (k + 1) k _ (by push_cast; ring)]
    rfl

end OMA.P

set_option maxRecDepth 8000 in
open OMA.P in
theorem OMA.solution : type_of% @OMA.S_oeis_a127905.main := by
  intro n hn
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 3 := ⟨n - 3, by omega⟩
  have t1 : M + 3 - 1 = M + 2 := by omega
  have t2 : M + 3 - 2 = M + 1 := by omega
  have t3 : M + 3 - 3 = M + 0 := by omega
  simp only [t1, t2, t3]
  have a0 : a (M + 3) = cz (M + 3) ((M : ℤ) + 2) := by
    rw [a_eq]
    congr 1 <;> omega
  have a1 : a (M + 2) = cz (M + 2) ((M : ℤ) + 1) := by
    rw [a_eq]
    congr 1 <;> omega
  have a2 : a (M + 1) = cz (M + 1) ((M : ℤ)) := by
    rw [a_eq]
    congr 1 <;> omega
  have a3 : a (M + 0) = cz (M) ((M : ℤ) - 1) := by
    rw [a_eq]
    congr 1 <;> omega
  rw [a0, a1, a2, a3]
  have i0 := zB' (M + 2) (M + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) ((M : ℤ) - 1) (by omega) (by ring) (by ring)
  have i1 := zB' (M + 1) (M + 2) ((M : ℤ) + 1) ((M : ℤ)) ((M : ℤ) - 2) (by omega) (by ring) (by ring)
  have i2 := zB' (M + 1) (M + 2) ((M : ℤ) + 2) ((M : ℤ) + 1) ((M : ℤ) - 1) (by omega) (by ring) (by ring)
  have i3 := zA' (M + 2) ((M : ℤ) + 2) ((M : ℤ) + 2) ((M : ℤ) + 1) ((M : ℤ) - 1) (by push_cast; ring) (by ring) (by ring)
  have i4 := zB' (M) (M + 1) ((M : ℤ) - 1) ((M : ℤ) - 2) ((M : ℤ) - 4) (by omega) (by ring) (by ring)
  have i5 := zB' (M) (M + 1) ((M : ℤ)) ((M : ℤ) - 1) ((M : ℤ) - 3) (by omega) (by ring) (by ring)
  have i6 := zB' (M) (M + 1) ((M : ℤ) + 1) ((M : ℤ)) ((M : ℤ) - 2) (by omega) (by ring) (by ring)
  have i7 := zA' (M + 1) ((M : ℤ) + 1) ((M : ℤ) + 1) ((M : ℤ)) ((M : ℤ) - 2) (by push_cast; ring) (by ring) (by ring)
  have i8 := zA' (M + 1) ((M : ℤ) + 1) ((M : ℤ) + 2) ((M : ℤ) + 1) ((M : ℤ) - 1) (by push_cast; ring) (by ring) (by ring)
  have i9 := zA' (M) ((M : ℤ)) ((M : ℤ) - 1) ((M : ℤ) - 2) ((M : ℤ) - 4) (by push_cast; ring) (by ring) (by ring)
  have i10 := zA' (M) ((M : ℤ)) ((M : ℤ)) ((M : ℤ) - 1) ((M : ℤ) - 3) (by push_cast; ring) (by ring) (by ring)
  have i11 := zA' (M) ((M : ℤ)) ((M : ℤ) + 1) ((M : ℤ)) ((M : ℤ) - 2) (by push_cast; ring) (by ring) (by ring)
  push_cast
  linear_combination (56 + 72 * (M : ℤ) + 30 * (M : ℤ) ^ 2 + 4 * (M : ℤ) ^ 3) * i0 + (-90 - 126 * (M : ℤ) - 56 * (M : ℤ) ^ 2 - 8 * (M : ℤ) ^ 3) * i1 + (72 + 96 * (M : ℤ) + 42 * (M : ℤ) ^ 2 + 6 * (M : ℤ) ^ 3) * i2 + (-8 - 8 * (M : ℤ) - 2 * (M : ℤ) ^ 2) * i3 + (216 + 288 * (M : ℤ) + 126 * (M : ℤ) ^ 2 + 18 * (M : ℤ) ^ 3) * i4 + (36 + 54 * (M : ℤ) + 26 * (M : ℤ) ^ 2 + 4 * (M : ℤ) ^ 3) * i5 + (-36 - 66 * (M : ℤ) - 36 * (M : ℤ) ^ 2 - 6 * (M : ℤ) ^ 3) * i6 + (18 + 18 * (M : ℤ) + 4 * (M : ℤ) ^ 2) * i7 + (36 + 30 * (M : ℤ) + 6 * (M : ℤ) ^ 2) * i8 + (-54 - 45 * (M : ℤ) - 9 * (M : ℤ) ^ 2) * i9 + (-12 - 10 * (M : ℤ) - 2 * (M : ℤ) ^ 2) * i10 + (-36 - 30 * (M : ℤ) - 6 * (M : ℤ) ^ 2) * i11
