import OMAStatements.S_oeis_a025182
import Mathlib

open OMA.S_oeis_a025182 Polynomial

namespace OMA.P

/-- coefficients of the powers of the polynomial -/
noncomputable def c (m j : ℕ) : ℤ := ((1 + X + X ^ 2 : ℤ[X]) ^ m).coeff j

lemma cBk (m k : ℕ) : c (m + 1) k = c m k + (if 1 ≤ k then c m (k - 1) else 0) + (if 2 ≤ k then c m (k - 2) else 0) := by
  unfold c
  have e : (1 + X + X ^ 2 : ℤ[X]) ^ (m + 1) = (1 + X + X ^ 2 : ℤ[X]) ^ m + (1 + X + X ^ 2 : ℤ[X]) ^ m * X ^ 1 + (1 + X + X ^ 2 : ℤ[X]) ^ m * X ^ 2 := by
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

lemma hd (m : ℕ) : ∀ Q : ℤ[X], Q = (1 + X + X ^ 2 : ℤ[X]) ^ m →
    X * derivative Q + X * derivative Q * X ^ 1 + X * derivative Q * X ^ 2
      = C (m : ℤ) * (Q * X ^ 1 + C 2 * (Q * X ^ 2)) := by
  intro Q hQ
  subst hQ
  rcases m with _ | k
  · simp
  · have hp : derivative (1 + X + X ^ 2 : ℤ[X]) = 1 + C 2 * X := by
      simp only [derivative_add, derivative_one, derivative_X, derivative_X_pow, zero_add, map_ofNat]
      norm_num
    rw [derivative_pow, hp]
    simp only [Nat.add_sub_cancel, map_ofNat]
    push_cast
    ring

lemma cAk (m k : ℕ) : (k : ℤ) * c m k + (if 1 ≤ k then ((k - 1 : ℕ) : ℤ) * c m (k - 1) else 0) + (if 2 ≤ k then ((k - 2 : ℕ) : ℤ) * c m (k - 2) else 0)
    = (m : ℤ) * ((if 1 ≤ k then c m (k - 1) else 0) + 2 * (if 2 ≤ k then c m (k - 2) else 0)) := by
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

lemma zB (L : ℕ) (j : ℤ) : cz (L + 1) j = cz L j + cz L (j - 1) + cz L (j - 2) := by
  rcases lt_or_ge j 0 with h | h
  · rw [cz_neg _ _ h, cz_neg _ _ h, cz_neg _ _ (by omega), cz_neg _ _ (by omega)]
    ring
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [cz_nat, cz_nat, cz_shift L k 1 ((k : ℤ) - 1) (by push_cast; ring), cz_shift L k 2 ((k : ℤ) - 2) (by push_cast; ring)]
    exact cBk L k

lemma zA (L : ℕ) (j : ℤ) : j * cz L j + (j - 1) * cz L (j - 1) + (j - 2) * cz L (j - 2)
    = (L : ℤ) * (cz L (j - 1) + 2 * cz L (j - 2)) := by
  rcases lt_or_ge j 0 with h | h
  · rw [cz_neg _ _ h, cz_neg _ _ (by omega), cz_neg _ _ (by omega)]
    ring
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [cz_nat, cz_shift_mul L k 1 ((k : ℤ) - 1) (by push_cast; ring), cz_shift_mul L k 2 ((k : ℤ) - 2) (by push_cast; ring), cz_shift L k 1 ((k : ℤ) - 1) (by push_cast; ring), cz_shift L k 2 ((k : ℤ) - 2) (by push_cast; ring)]
    exact cAk L k

lemma zB' (L L' : ℕ) (j j1 j2 : ℤ) (hL : L' = L + 1) (h1 : j1 = j - 1) (h2 : j2 = j - 2) :
    cz L' j = cz L j + cz L j1 + cz L j2 := by
  subst hL h1 h2
  exact zB L j

lemma zA' (L : ℕ) (Lz j j1 j2 : ℤ) (hL : Lz = L) (h1 : j1 = j - 1) (h2 : j2 = j - 2) :
    j * cz L j + j1 * cz L j1 + j2 * cz L j2 = Lz * (cz L j1 + 2 * cz L j2) := by
  subst hL h1 h2
  exact zA L j


lemma a_eq (m : ℕ) : a (m + 1) = cz m ((m : ℤ) + 5) + cz m ((m : ℤ) + 3) := by
  unfold a
  rw [Nat.add_sub_cancel, cz_shift m (m + 1 + 4) 0 ((m : ℤ) + 5) (by push_cast; ring), cz_shift m (m + 1 + 4) 2 ((m : ℤ) + 3) (by push_cast; ring)]
  unfold c
  rw [show (1 + X ^ 2 : ℤ[X]) * (1 + X + X ^ 2 : ℤ[X]) ^ m = (1 + X + X ^ 2 : ℤ[X]) ^ m + (1 + X + X ^ 2 : ℤ[X]) ^ m * X ^ 2 by ring]
  simp only [coeff_add, coeff_mul_X_pow']
  split_ifs <;> first | omega | (simp only [Nat.sub_zero]; ring1) | (simp; ring1) | simp

lemma a_eq' (m : ℕ) (j0 j1 : ℤ) (h0 : j0 = (m : ℤ) + 5) (h1 : j1 = (m : ℤ) + 3) :
    a (m + 1) = cz m j0 + cz m j1 := by
  subst h0 h1
  exact a_eq m

set_option maxRecDepth 8000 in
lemma part0 : ∀ n : ℕ, 8 ≤ n →
      -((n : ℤ) - 4) * ((n : ℤ) + 4) * a n + (4 * (n : ℤ) ^ 2 - 7 * (n : ℤ) - 29) * a (n - 1)
        + (-2 * (n : ℤ) ^ 2 + 17 * (n : ℤ) - 2) * a (n - 2)
        - (4 * (n : ℤ) + 1) * ((n : ℤ) - 3) * a (n - 3)
        + 3 * ((n : ℤ) - 3) * ((n : ℤ) - 4) * a (n - 4) = 0 := by
  intro n hn
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 8 := ⟨n - 8, by omega⟩
  have t1 : M + 8 - 1 = M + 7 := by omega
  have t2 : M + 8 - 2 = M + 6 := by omega
  have t3 : M + 8 - 3 = M + 5 := by omega
  have t4 : M + 8 - 4 = M + 4 := by omega
  simp only [t1, t2, t3, t4]
  have a0 : a (M + 8) = cz (M + 7) ((M : ℤ) + 12) + cz (M + 7) ((M : ℤ) + 10) :=
    a_eq' (M + 7) _ _ (by push_cast; ring) (by push_cast; ring)
  have a1 : a (M + 7) = cz (M + 6) ((M : ℤ) + 11) + cz (M + 6) ((M : ℤ) + 9) :=
    a_eq' (M + 6) _ _ (by push_cast; ring) (by push_cast; ring)
  have a2 : a (M + 6) = cz (M + 5) ((M : ℤ) + 10) + cz (M + 5) ((M : ℤ) + 8) :=
    a_eq' (M + 5) _ _ (by push_cast; ring) (by push_cast; ring)
  have a3 : a (M + 5) = cz (M + 4) ((M : ℤ) + 9) + cz (M + 4) ((M : ℤ) + 7) :=
    a_eq' (M + 4) _ _ (by push_cast; ring) (by push_cast; ring)
  have a4 : a (M + 4) = cz (M + 3) ((M : ℤ) + 8) + cz (M + 3) ((M : ℤ) + 6) :=
    a_eq' (M + 3) _ _ (by push_cast; ring) (by push_cast; ring)
  rw [a0, a1, a2, a3, a4]
  have i0 := zB' (M + 6) (M + 7) ((M : ℤ) + 9) ((M : ℤ) + 8) ((M : ℤ) + 7) (by omega) (by ring) (by ring)
  have i1 := zB' (M + 6) (M + 7) ((M : ℤ) + 10) ((M : ℤ) + 9) ((M : ℤ) + 8) (by omega) (by ring) (by ring)
  have i2 := zB' (M + 6) (M + 7) ((M : ℤ) + 11) ((M : ℤ) + 10) ((M : ℤ) + 9) (by omega) (by ring) (by ring)
  have i3 := zA' (M + 7) ((M : ℤ) + 7) ((M : ℤ) + 11) ((M : ℤ) + 10) ((M : ℤ) + 9) (by push_cast; ring) (by ring) (by ring)
  have i4 := zA' (M + 7) ((M : ℤ) + 7) ((M : ℤ) + 12) ((M : ℤ) + 11) ((M : ℤ) + 10) (by push_cast; ring) (by ring) (by ring)
  have i5 := zB' (M + 5) (M + 6) ((M : ℤ) + 8) ((M : ℤ) + 7) ((M : ℤ) + 6) (by omega) (by ring) (by ring)
  have i6 := zB' (M + 5) (M + 6) ((M : ℤ) + 9) ((M : ℤ) + 8) ((M : ℤ) + 7) (by omega) (by ring) (by ring)
  have i7 := zA' (M + 6) ((M : ℤ) + 6) ((M : ℤ) + 9) ((M : ℤ) + 8) ((M : ℤ) + 7) (by push_cast; ring) (by ring) (by ring)
  have i8 := zB' (M + 5) (M + 6) ((M : ℤ) + 10) ((M : ℤ) + 9) ((M : ℤ) + 8) (by omega) (by ring) (by ring)
  have i9 := zA' (M + 6) ((M : ℤ) + 6) ((M : ℤ) + 10) ((M : ℤ) + 9) ((M : ℤ) + 8) (by push_cast; ring) (by ring) (by ring)
  have i10 := zB' (M + 4) (M + 5) ((M : ℤ) + 7) ((M : ℤ) + 6) ((M : ℤ) + 5) (by omega) (by ring) (by ring)
  have i11 := zB' (M + 4) (M + 5) ((M : ℤ) + 8) ((M : ℤ) + 7) ((M : ℤ) + 6) (by omega) (by ring) (by ring)
  have i12 := zA' (M + 5) ((M : ℤ) + 5) ((M : ℤ) + 8) ((M : ℤ) + 7) ((M : ℤ) + 6) (by push_cast; ring) (by ring) (by ring)
  have i13 := zB' (M + 4) (M + 5) ((M : ℤ) + 9) ((M : ℤ) + 8) ((M : ℤ) + 7) (by omega) (by ring) (by ring)
  have i14 := zA' (M + 5) ((M : ℤ) + 5) ((M : ℤ) + 9) ((M : ℤ) + 8) ((M : ℤ) + 7) (by push_cast; ring) (by ring) (by ring)
  have i15 := zB' (M + 3) (M + 4) ((M : ℤ) + 6) ((M : ℤ) + 5) ((M : ℤ) + 4) (by omega) (by ring) (by ring)
  have i16 := zB' (M + 3) (M + 4) ((M : ℤ) + 7) ((M : ℤ) + 6) ((M : ℤ) + 5) (by omega) (by ring) (by ring)
  have i17 := zA' (M + 4) ((M : ℤ) + 4) ((M : ℤ) + 7) ((M : ℤ) + 6) ((M : ℤ) + 5) (by push_cast; ring) (by ring) (by ring)
  have i18 := zB' (M + 3) (M + 4) ((M : ℤ) + 8) ((M : ℤ) + 7) ((M : ℤ) + 6) (by omega) (by ring) (by ring)
  have i19 := zA' (M + 4) ((M : ℤ) + 4) ((M : ℤ) + 8) ((M : ℤ) + 7) ((M : ℤ) + 6) (by push_cast; ring) (by ring) (by ring)
  have i20 := zA' (M + 3) ((M : ℤ) + 3) ((M : ℤ) + 6) ((M : ℤ) + 5) ((M : ℤ) + 4) (by push_cast; ring) (by ring) (by ring)
  have i21 := zA' (M + 3) ((M : ℤ) + 3) ((M : ℤ) + 7) ((M : ℤ) + 6) ((M : ℤ) + 5) (by push_cast; ring) (by ring) (by ring)
  push_cast
  linear_combination (85 + 37 * (M : ℤ) + 4 * (M : ℤ) ^ 2) * i0 + (-115 - 36 * (M : ℤ) - 2 * (M : ℤ) ^ 2) * i1 + (-171 - 57 * (M : ℤ) - 4 * (M : ℤ) ^ 2) * i2 + (17 + 4 * (M : ℤ)) * i3 + (-4 - (M : ℤ)) * i4 + (-108 - 51 * (M : ℤ) - 6 * (M : ℤ) ^ 2) * i5 + (207 + 78 * (M : ℤ) + 6 * (M : ℤ) ^ 2) * i6 + (-17 - 4 * (M : ℤ)) * i7 + (-6 + 15 * (M : ℤ) + 2 * (M : ℤ) ^ 2) * i8 + (-28 - 8 * (M : ℤ)) * i9 + (57 + 31 * (M : ℤ) + 4 * (M : ℤ) ^ 2) * i10 + (-129 - 60 * (M : ℤ) - 6 * (M : ℤ) ^ 2) * i11 + (27 + 6 * (M : ℤ)) * i12 + (165 + 53 * (M : ℤ) + 4 * (M : ℤ) ^ 2) * i13 + (4 + 4 * (M : ℤ)) * i14 + (-10 - 7 * (M : ℤ) - (M : ℤ) ^ 2) * i15 + (25 + 15 * (M : ℤ) + 2 * (M : ℤ) ^ 2) * i16 + (-19 - 4 * (M : ℤ)) * i17 + (-60 - 27 * (M : ℤ) - 3 * (M : ℤ) ^ 2) * i18 + (12 + (M : ℤ)) * i19 + (5 + (M : ℤ)) * i20 + (-5 - (M : ℤ)) * i21

set_option maxRecDepth 8000 in
lemma part1 : ∀ n : ℕ, 6 ≤ n →
      -((n : ℤ) - 4) * ((n : ℤ) + 4) * ((n : ℤ) ^ 2 - 3 * (n : ℤ) + 6) * a n
        + ((n : ℤ) - 1) * (2 * (n : ℤ) ^ 3 - 5 * (n : ℤ) ^ 2 + 11 * (n : ℤ) - 36) * a (n - 1)
        + 3 * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) ^ 2 - (n : ℤ) + 4) * a (n - 2) = 0 := by
  intro n hn
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 6 := ⟨n - 6, by omega⟩
  have t1 : M + 6 - 1 = M + 5 := by omega
  have t2 : M + 6 - 2 = M + 4 := by omega
  simp only [t1, t2]
  have a0 : a (M + 6) = cz (M + 5) ((M : ℤ) + 10) + cz (M + 5) ((M : ℤ) + 8) :=
    a_eq' (M + 5) _ _ (by push_cast; ring) (by push_cast; ring)
  have a1 : a (M + 5) = cz (M + 4) ((M : ℤ) + 9) + cz (M + 4) ((M : ℤ) + 7) :=
    a_eq' (M + 4) _ _ (by push_cast; ring) (by push_cast; ring)
  have a2 : a (M + 4) = cz (M + 3) ((M : ℤ) + 8) + cz (M + 3) ((M : ℤ) + 6) :=
    a_eq' (M + 3) _ _ (by push_cast; ring) (by push_cast; ring)
  rw [a0, a1, a2]
  have i0 := zB' (M + 4) (M + 5) ((M : ℤ) + 7) ((M : ℤ) + 6) ((M : ℤ) + 5) (by omega) (by ring) (by ring)
  have i1 := zB' (M + 4) (M + 5) ((M : ℤ) + 8) ((M : ℤ) + 7) ((M : ℤ) + 6) (by omega) (by ring) (by ring)
  have i2 := zB' (M + 4) (M + 5) ((M : ℤ) + 9) ((M : ℤ) + 8) ((M : ℤ) + 7) (by omega) (by ring) (by ring)
  have i3 := zA' (M + 5) ((M : ℤ) + 5) ((M : ℤ) + 9) ((M : ℤ) + 8) ((M : ℤ) + 7) (by push_cast; ring) (by ring) (by ring)
  have i4 := zA' (M + 5) ((M : ℤ) + 5) ((M : ℤ) + 10) ((M : ℤ) + 9) ((M : ℤ) + 8) (by push_cast; ring) (by ring) (by ring)
  have i5 := zB' (M + 3) (M + 4) ((M : ℤ) + 6) ((M : ℤ) + 5) ((M : ℤ) + 4) (by omega) (by ring) (by ring)
  have i6 := zB' (M + 3) (M + 4) ((M : ℤ) + 7) ((M : ℤ) + 6) ((M : ℤ) + 5) (by omega) (by ring) (by ring)
  have i7 := zA' (M + 4) ((M : ℤ) + 4) ((M : ℤ) + 7) ((M : ℤ) + 6) ((M : ℤ) + 5) (by push_cast; ring) (by ring) (by ring)
  have i8 := zB' (M + 3) (M + 4) ((M : ℤ) + 8) ((M : ℤ) + 7) ((M : ℤ) + 6) (by omega) (by ring) (by ring)
  have i9 := zA' (M + 4) ((M : ℤ) + 4) ((M : ℤ) + 8) ((M : ℤ) + 7) ((M : ℤ) + 6) (by push_cast; ring) (by ring) (by ring)
  have i10 := zA' (M + 3) ((M : ℤ) + 3) ((M : ℤ) + 6) ((M : ℤ) + 5) ((M : ℤ) + 4) (by push_cast; ring) (by ring) (by ring)
  have i11 := zA' (M + 3) ((M : ℤ) + 3) ((M : ℤ) + 7) ((M : ℤ) + 6) ((M : ℤ) + 5) (by push_cast; ring) (by ring) (by ring)
  push_cast
  linear_combination (534 + 547 * (M : ℤ) + 204 * (M : ℤ) ^ 2 + 33 * (M : ℤ) ^ 3 + 2 * (M : ℤ) ^ 4) * i0 + (-1110 - 969 * (M : ℤ) - 297 * (M : ℤ) ^ 2 - 40 * (M : ℤ) ^ 3 - 2 * (M : ℤ) ^ 4) * i1 + (-1410 - 1117 * (M : ℤ) - 322 * (M : ℤ) ^ 2 - 41 * (M : ℤ) ^ 3 - 2 * (M : ℤ) ^ 4) * i2 + (178 + 123 * (M : ℤ) + 27 * (M : ℤ) ^ 2 + 2 * (M : ℤ) ^ 3) * i3 + (-48 - 42 * (M : ℤ) - 11 * (M : ℤ) ^ 2 - (M : ℤ) ^ 3) * i4 + (-340 - 348 * (M : ℤ) - 121 * (M : ℤ) ^ 2 - 18 * (M : ℤ) ^ 3 - (M : ℤ) ^ 4) * i5 + (850 + 785 * (M : ℤ) + 258 * (M : ℤ) ^ 2 + 37 * (M : ℤ) ^ 3 + 2 * (M : ℤ) ^ 4) * i6 + (-178 - 123 * (M : ℤ) - 27 * (M : ℤ) ^ 2 - 2 * (M : ℤ) ^ 3) * i7 + (-2040 - 1578 * (M : ℤ) - 459 * (M : ℤ) ^ 2 - 60 * (M : ℤ) ^ 3 - 3 * (M : ℤ) ^ 4) * i8 + (-60 - 56 * (M : ℤ) - 13 * (M : ℤ) ^ 2 - (M : ℤ) ^ 3) * i9 + (170 + 89 * (M : ℤ) + 16 * (M : ℤ) ^ 2 + (M : ℤ) ^ 3) * i10 + (-170 - 89 * (M : ℤ) - 16 * (M : ℤ) ^ 2 - (M : ℤ) ^ 3) * i11

end OMA.P

theorem OMA.solution : type_of% @OMA.S_oeis_a025182.main :=
  ⟨OMA.P.part0, OMA.P.part1⟩
