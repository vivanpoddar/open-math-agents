import OMAStatements.S_oeis_a026085
import Mathlib

open OMA.S_oeis_a026085 Polynomial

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


lemma a_eq (m : ℕ) : a (m + 3) = cz m ((m : ℤ) + 5) + 3 * cz m ((m : ℤ) + 3) + 3 * cz m ((m : ℤ) + 1) + cz m ((m : ℤ) - 1) := by
  unfold a
  rw [Nat.add_sub_cancel, cz_shift m (m + 3 + 2) 0 ((m : ℤ) + 5) (by push_cast; ring), cz_shift m (m + 3 + 2) 2 ((m : ℤ) + 3) (by push_cast; ring), cz_shift m (m + 3 + 2) 4 ((m : ℤ) + 1) (by push_cast; ring), cz_shift m (m + 3 + 2) 6 ((m : ℤ) - 1) (by push_cast; ring)]
  unfold c
  rw [show (1 + X ^ 2 : ℤ[X]) ^ 3 * (1 + X + X ^ 2 : ℤ[X]) ^ m = (1 + X + X ^ 2 : ℤ[X]) ^ m + (1 + X + X ^ 2 : ℤ[X]) ^ m * X ^ 2 + (1 + X + X ^ 2 : ℤ[X]) ^ m * X ^ 2 + (1 + X + X ^ 2 : ℤ[X]) ^ m * X ^ 2 + (1 + X + X ^ 2 : ℤ[X]) ^ m * X ^ 4 + (1 + X + X ^ 2 : ℤ[X]) ^ m * X ^ 4 + (1 + X + X ^ 2 : ℤ[X]) ^ m * X ^ 4 + (1 + X + X ^ 2 : ℤ[X]) ^ m * X ^ 6 by ring]
  simp only [coeff_add, coeff_mul_X_pow']
  split_ifs <;> first | omega | (simp only [Nat.sub_zero]; ring1) | (simp; ring1) | simp

lemma a_eq' (m : ℕ) (j0 j1 j2 j3 : ℤ) (h0 : j0 = (m : ℤ) + 5) (h1 : j1 = (m : ℤ) + 3) (h2 : j2 = (m : ℤ) + 1) (h3 : j3 = (m : ℤ) - 1) :
    a (m + 3) = cz m j0 + 3 * cz m j1 + 3 * cz m j2 + cz m j3 := by
  subst h0 h1 h2 h3
  exact a_eq m

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
lemma part0 : ∀ n : ℕ, 9 ≤ n →
    ((n : ℤ) + 2) * a n + (-5 * (n : ℤ) - 1) * a (n - 1) + 4 * ((n : ℤ) - 4) * a (n - 2)
      + 8 * ((n : ℤ) - 1) * a (n - 3) + (-5 * (n : ℤ) + 34) * a (n - 4)
      + 3 * (-(n : ℤ) + 7) * a (n - 5) = 0 := by
  intro n hn
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 9 := ⟨n - 9, by omega⟩
  have t1 : M + 9 - 1 = M + 8 := by omega
  have t2 : M + 9 - 2 = M + 7 := by omega
  have t3 : M + 9 - 3 = M + 6 := by omega
  have t4 : M + 9 - 4 = M + 5 := by omega
  have t5 : M + 9 - 5 = M + 4 := by omega
  simp only [t1, t2, t3, t4, t5]
  have a0 : a (M + 9) = cz (M + 6) ((M : ℤ) + 11) + 3 * cz (M + 6) ((M : ℤ) + 9) + 3 * cz (M + 6) ((M : ℤ) + 7) + cz (M + 6) ((M : ℤ) + 5) :=
    a_eq' (M + 6) _ _ _ _ (by push_cast; ring) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  have a1 : a (M + 8) = cz (M + 5) ((M : ℤ) + 10) + 3 * cz (M + 5) ((M : ℤ) + 8) + 3 * cz (M + 5) ((M : ℤ) + 6) + cz (M + 5) ((M : ℤ) + 4) :=
    a_eq' (M + 5) _ _ _ _ (by push_cast; ring) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  have a2 : a (M + 7) = cz (M + 4) ((M : ℤ) + 9) + 3 * cz (M + 4) ((M : ℤ) + 7) + 3 * cz (M + 4) ((M : ℤ) + 5) + cz (M + 4) ((M : ℤ) + 3) :=
    a_eq' (M + 4) _ _ _ _ (by push_cast; ring) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  have a3 : a (M + 6) = cz (M + 3) ((M : ℤ) + 8) + 3 * cz (M + 3) ((M : ℤ) + 6) + 3 * cz (M + 3) ((M : ℤ) + 4) + cz (M + 3) ((M : ℤ) + 2) :=
    a_eq' (M + 3) _ _ _ _ (by push_cast; ring) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  have a4 : a (M + 5) = cz (M + 2) ((M : ℤ) + 7) + 3 * cz (M + 2) ((M : ℤ) + 5) + 3 * cz (M + 2) ((M : ℤ) + 3) + cz (M + 2) ((M : ℤ) + 1) :=
    a_eq' (M + 2) _ _ _ _ (by push_cast; ring) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  have a5 : a (M + 4) = cz (M + 1) ((M : ℤ) + 6) + 3 * cz (M + 1) ((M : ℤ) + 4) + 3 * cz (M + 1) ((M : ℤ) + 2) + cz (M + 1) (M : ℤ) :=
    a_eq' (M + 1) _ _ _ _ (by push_cast; ring) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  rw [a0, a1, a2, a3, a4, a5]
  have i0 := zB' (M + 5) (M + 6) ((M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) (by omega) (by ring) (by ring)
  have i1 := zB' (M + 5) (M + 6) ((M : ℤ) + 5) ((M : ℤ) + 4) ((M : ℤ) + 3) (by omega) (by ring) (by ring)
  have i2 := zB' (M + 5) (M + 6) ((M : ℤ) + 6) ((M : ℤ) + 5) ((M : ℤ) + 4) (by omega) (by ring) (by ring)
  have i3 := zA' (M + 6) ((M : ℤ) + 6) ((M : ℤ) + 6) ((M : ℤ) + 5) ((M : ℤ) + 4) (by push_cast; ring) (by ring) (by ring)
  have i4 := zB' (M + 5) (M + 6) ((M : ℤ) + 7) ((M : ℤ) + 6) ((M : ℤ) + 5) (by omega) (by ring) (by ring)
  have i5 := zA' (M + 6) ((M : ℤ) + 6) ((M : ℤ) + 7) ((M : ℤ) + 6) ((M : ℤ) + 5) (by push_cast; ring) (by ring) (by ring)
  have i6 := zB' (M + 5) (M + 6) ((M : ℤ) + 8) ((M : ℤ) + 7) ((M : ℤ) + 6) (by omega) (by ring) (by ring)
  have i7 := zA' (M + 6) ((M : ℤ) + 6) ((M : ℤ) + 8) ((M : ℤ) + 7) ((M : ℤ) + 6) (by push_cast; ring) (by ring) (by ring)
  have i8 := zB' (M + 5) (M + 6) ((M : ℤ) + 9) ((M : ℤ) + 8) ((M : ℤ) + 7) (by omega) (by ring) (by ring)
  have i9 := zA' (M + 6) ((M : ℤ) + 6) ((M : ℤ) + 9) ((M : ℤ) + 8) ((M : ℤ) + 7) (by push_cast; ring) (by ring) (by ring)
  have i10 := zB' (M + 5) (M + 6) ((M : ℤ) + 10) ((M : ℤ) + 9) ((M : ℤ) + 8) (by omega) (by ring) (by ring)
  have i11 := zA' (M + 6) ((M : ℤ) + 6) ((M : ℤ) + 10) ((M : ℤ) + 9) ((M : ℤ) + 8) (by push_cast; ring) (by ring) (by ring)
  have i12 := zA' (M + 6) ((M : ℤ) + 6) ((M : ℤ) + 11) ((M : ℤ) + 10) ((M : ℤ) + 9) (by push_cast; ring) (by ring) (by ring)
  have i13 := zB' (M + 4) (M + 5) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (by omega) (by ring) (by ring)
  have i14 := zB' (M + 4) (M + 5) ((M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) (by omega) (by ring) (by ring)
  have i15 := zA' (M + 5) ((M : ℤ) + 5) ((M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) (by push_cast; ring) (by ring) (by ring)
  have i16 := zB' (M + 4) (M + 5) ((M : ℤ) + 5) ((M : ℤ) + 4) ((M : ℤ) + 3) (by omega) (by ring) (by ring)
  have i17 := zA' (M + 5) ((M : ℤ) + 5) ((M : ℤ) + 5) ((M : ℤ) + 4) ((M : ℤ) + 3) (by push_cast; ring) (by ring) (by ring)
  have i18 := zB' (M + 4) (M + 5) ((M : ℤ) + 6) ((M : ℤ) + 5) ((M : ℤ) + 4) (by omega) (by ring) (by ring)
  have i19 := zB' (M + 4) (M + 5) ((M : ℤ) + 7) ((M : ℤ) + 6) ((M : ℤ) + 5) (by omega) (by ring) (by ring)
  have i20 := zB' (M + 4) (M + 5) ((M : ℤ) + 8) ((M : ℤ) + 7) ((M : ℤ) + 6) (by omega) (by ring) (by ring)
  have i21 := zB' (M + 4) (M + 5) ((M : ℤ) + 9) ((M : ℤ) + 8) ((M : ℤ) + 7) (by omega) (by ring) (by ring)
  have i22 := zB' (M + 3) (M + 4) ((M : ℤ) + 2) ((M : ℤ) + 1) (M : ℤ) (by omega) (by ring) (by ring)
  have i23 := zB' (M + 3) (M + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (by omega) (by ring) (by ring)
  have i24 := zA' (M + 4) ((M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (by push_cast; ring) (by ring) (by ring)
  have i25 := zB' (M + 3) (M + 4) ((M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) (by omega) (by ring) (by ring)
  have i26 := zA' (M + 4) ((M : ℤ) + 4) ((M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) (by push_cast; ring) (by ring) (by ring)
  have i27 := zB' (M + 3) (M + 4) ((M : ℤ) + 5) ((M : ℤ) + 4) ((M : ℤ) + 3) (by omega) (by ring) (by ring)
  have i28 := zB' (M + 3) (M + 4) ((M : ℤ) + 6) ((M : ℤ) + 5) ((M : ℤ) + 4) (by omega) (by ring) (by ring)
  have i29 := zB' (M + 3) (M + 4) ((M : ℤ) + 7) ((M : ℤ) + 6) ((M : ℤ) + 5) (by omega) (by ring) (by ring)
  have i30 := zB' (M + 3) (M + 4) ((M : ℤ) + 8) ((M : ℤ) + 7) ((M : ℤ) + 6) (by omega) (by ring) (by ring)
  have i31 := zB' (M + 2) (M + 3) ((M : ℤ) + 1) (M : ℤ) ((M : ℤ) - 1) (by omega) (by ring) (by ring)
  have i32 := zB' (M + 2) (M + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (M : ℤ) (by omega) (by ring) (by ring)
  have i33 := zA' (M + 3) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (M : ℤ) (by push_cast; ring) (by ring) (by ring)
  have i34 := zB' (M + 2) (M + 3) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (by omega) (by ring) (by ring)
  have i35 := zA' (M + 3) ((M : ℤ) + 3) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (by push_cast; ring) (by ring) (by ring)
  have i36 := zB' (M + 2) (M + 3) ((M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) (by omega) (by ring) (by ring)
  have i37 := zB' (M + 2) (M + 3) ((M : ℤ) + 5) ((M : ℤ) + 4) ((M : ℤ) + 3) (by omega) (by ring) (by ring)
  have i38 := zB' (M + 2) (M + 3) ((M : ℤ) + 6) ((M : ℤ) + 5) ((M : ℤ) + 4) (by omega) (by ring) (by ring)
  have i39 := zB' (M + 2) (M + 3) ((M : ℤ) + 7) ((M : ℤ) + 6) ((M : ℤ) + 5) (by omega) (by ring) (by ring)
  have i40 := zB' (M + 1) (M + 2) (M : ℤ) ((M : ℤ) - 1) ((M : ℤ) - 2) (by omega) (by ring) (by ring)
  have i41 := zB' (M + 1) (M + 2) ((M : ℤ) + 1) (M : ℤ) ((M : ℤ) - 1) (by omega) (by ring) (by ring)
  have i42 := zA' (M + 2) ((M : ℤ) + 2) ((M : ℤ) + 1) (M : ℤ) ((M : ℤ) - 1) (by push_cast; ring) (by ring) (by ring)
  have i43 := zB' (M + 1) (M + 2) ((M : ℤ) + 2) ((M : ℤ) + 1) (M : ℤ) (by omega) (by ring) (by ring)
  have i44 := zA' (M + 2) ((M : ℤ) + 2) ((M : ℤ) + 2) ((M : ℤ) + 1) (M : ℤ) (by push_cast; ring) (by ring) (by ring)
  have i45 := zB' (M + 1) (M + 2) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (by omega) (by ring) (by ring)
  have i46 := zB' (M + 1) (M + 2) ((M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) (by omega) (by ring) (by ring)
  have i47 := zB' (M + 1) (M + 2) ((M : ℤ) + 5) ((M : ℤ) + 4) ((M : ℤ) + 3) (by omega) (by ring) (by ring)
  have i48 := zB' (M + 1) (M + 2) ((M : ℤ) + 6) ((M : ℤ) + 5) ((M : ℤ) + 4) (by omega) (by ring) (by ring)
  have i49 := zA' (M + 1) ((M : ℤ) + 1) (M : ℤ) ((M : ℤ) - 1) ((M : ℤ) - 2) (by push_cast; ring) (by ring) (by ring)
  have i50 := zA' (M + 1) ((M : ℤ) + 1) ((M : ℤ) + 1) (M : ℤ) ((M : ℤ) - 1) (by push_cast; ring) (by ring) (by ring)
  push_cast
  have hden : (2520 + 2754 * (M : ℤ) + 1175 * (M : ℤ) ^ 2 + 245 * (M : ℤ) ^ 3 + 25 * (M : ℤ) ^ 4 + (M : ℤ) ^ 5 : ℤ) ≠ 0 := by positivity
  refine (mul_eq_zero.mp (?_ : (2520 + 2754 * (M : ℤ) + 1175 * (M : ℤ) ^ 2 + 245 * (M : ℤ) ^ 3 + 25 * (M : ℤ) ^ 4 + (M : ℤ) ^ 5 : ℤ) * _ = 0)).resolve_left hden
  linear_combination (436800 + 523000 * (M : ℤ) + 253918 * (M : ℤ) ^ 2 + 64093 * (M : ℤ) ^ 3 + 8887 * (M : ℤ) ^ 4 + 643 * (M : ℤ) ^ 5 + 19 * (M : ℤ) ^ 6) * i0 + (301560 + 363722 * (M : ℤ) + 178127 * (M : ℤ) ^ 2 + 45419 * (M : ℤ) ^ 3 + 6371 * (M : ℤ) ^ 4 + 467 * (M : ℤ) ^ 5 + 14 * (M : ℤ) ^ 6) * i1 + (-630000 - 786780 * (M : ℤ) - 401156 * (M : ℤ) ^ 2 - 107075 * (M : ℤ) ^ 3 - 15805 * (M : ℤ) ^ 4 - 1225 * (M : ℤ) ^ 5 - 39 * (M : ℤ) ^ 6) * i2 + (54600 + 58550 * (M : ℤ) + 24421 * (M : ℤ) ^ 2 + 4959 * (M : ℤ) ^ 3 + 491 * (M : ℤ) ^ 4 + 19 * (M : ℤ) ^ 5) * i3 + (78120 + 92934 * (M : ℤ) + 44687 * (M : ℤ) ^ 2 + 11120 * (M : ℤ) ^ 3 + 1510 * (M : ℤ) ^ 4 + 106 * (M : ℤ) ^ 5 + 3 * (M : ℤ) ^ 6) * i4 + (31320 + 34434 * (M : ℤ) + 14799 * (M : ℤ) ^ 2 + 3113 * (M : ℤ) ^ 3 + 321 * (M : ℤ) ^ 4 + 13 * (M : ℤ) ^ 5) * i5 + (287280 + 351756 * (M : ℤ) + 175260 * (M : ℤ) ^ 2 + 45555 * (M : ℤ) ^ 3 + 6525 * (M : ℤ) ^ 4 + 489 * (M : ℤ) ^ 5 + 15 * (M : ℤ) ^ 6) * i6 + (-50400 - 55080 * (M : ℤ) - 23500 * (M : ℤ) ^ 2 - 4900 * (M : ℤ) ^ 3 - 500 * (M : ℤ) ^ 4 - 20 * (M : ℤ) ^ 5) * i7 + (-166320 - 204444 * (M : ℤ) - 102336 * (M : ℤ) ^ 2 - 26745 * (M : ℤ) ^ 3 - 3855 * (M : ℤ) ^ 4 - 291 * (M : ℤ) ^ 5 - 9 * (M : ℤ) ^ 6) * i8 + (32760 + 35802 * (M : ℤ) + 15275 * (M : ℤ) ^ 2 + 3185 * (M : ℤ) ^ 3 + 325 * (M : ℤ) ^ 4 + 13 * (M : ℤ) ^ 5) * i9 + (115920 + 139284 * (M : ℤ) + 67820 * (M : ℤ) ^ 2 + 17145 * (M : ℤ) ^ 3 + 2375 * (M : ℤ) ^ 4 + 171 * (M : ℤ) ^ 5 + 5 * (M : ℤ) ^ 6) * i10 + (-12600 - 13770 * (M : ℤ) - 5875 * (M : ℤ) ^ 2 - 1225 * (M : ℤ) ^ 3 - 125 * (M : ℤ) ^ 4 - 5 * (M : ℤ) ^ 5) * i11 + (2520 + 2754 * (M : ℤ) + 1175 * (M : ℤ) ^ 2 + 245 * (M : ℤ) ^ 3 + 25 * (M : ℤ) ^ 4 + (M : ℤ) ^ 5) * i12 + (-631512 - 763434 * (M : ℤ) - 375509 * (M : ℤ) ^ 2 - 96430 * (M : ℤ) ^ 3 - 13668 * (M : ℤ) ^ 4 - 1016 * (M : ℤ) ^ 5 - 31 * (M : ℤ) ^ 6) * i13 + (30744 + 56178 * (M : ℤ) + 38527 * (M : ℤ) ^ 2 + 13085 * (M : ℤ) ^ 3 + 2361 * (M : ℤ) ^ 4 + 217 * (M : ℤ) ^ 5 + 8 * (M : ℤ) ^ 6) * i14 + (-54600 - 58550 * (M : ℤ) - 24421 * (M : ℤ) ^ 2 - 4959 * (M : ℤ) ^ 3 - 491 * (M : ℤ) ^ 4 - 19 * (M : ℤ) ^ 5) * i15 + (650160 + 816372 * (M : ℤ) + 418818 * (M : ℤ) ^ 2 + 112560 * (M : ℤ) ^ 3 + 16740 * (M : ℤ) ^ 4 + 1308 * (M : ℤ) ^ 5 + 42 * (M : ℤ) ^ 6) * i16 + (-180096 - 193280 * (M : ℤ) - 80776 * (M : ℤ) ^ 2 - 16464 * (M : ℤ) ^ 3 - 1640 * (M : ℤ) ^ 4 - 64 * (M : ℤ) ^ 5) * i17 + (-612360 - 759942 * (M : ℤ) - 384669 * (M : ℤ) ^ 2 - 101835 * (M : ℤ) ^ 3 - 14895 * (M : ℤ) ^ 4 - 1143 * (M : ℤ) ^ 5 - 36 * (M : ℤ) ^ 6) * i18 + (199080 + 240246 * (M : ℤ) + 117611 * (M : ℤ) ^ 2 + 29930 * (M : ℤ) ^ 3 + 4180 * (M : ℤ) ^ 4 + 304 * (M : ℤ) ^ 5 + 9 * (M : ℤ) ^ 6) * i19 + (-110880 - 131256 * (M : ℤ) - 62716 * (M : ℤ) ^ 2 - 15480 * (M : ℤ) ^ 3 - 2080 * (M : ℤ) ^ 4 - 144 * (M : ℤ) ^ 5 - 4 * (M : ℤ) ^ 6) * i20 + (-50400 - 65160 * (M : ℤ) - 34516 * (M : ℤ) ^ 2 - 9600 * (M : ℤ) ^ 3 - 1480 * (M : ℤ) ^ 4 - 120 * (M : ℤ) ^ 5 - 4 * (M : ℤ) ^ 6) * i21 + (196560 + 232452 * (M : ℤ) + 112188 * (M : ℤ) ^ 2 + 28397 * (M : ℤ) ^ 3 + 3987 * (M : ℤ) ^ 4 + 295 * (M : ℤ) ^ 5 + 9 * (M : ℤ) ^ 6) * i22 + (-68040 - 97038 * (M : ℤ) - 55881 * (M : ℤ) ^ 2 - 16659 * (M : ℤ) ^ 3 - 2719 * (M : ℤ) ^ 4 - 231 * (M : ℤ) ^ 5 - 8 * (M : ℤ) ^ 6) * i23 + (90216 + 96174 * (M : ℤ) + 39905 * (M : ℤ) ^ 2 + 8075 * (M : ℤ) ^ 3 + 799 * (M : ℤ) ^ 4 + 31 * (M : ℤ) ^ 5) * i24 + (-342720 - 419904 * (M : ℤ) - 209372 * (M : ℤ) ^ 2 - 54470 * (M : ℤ) ^ 3 - 7810 * (M : ℤ) ^ 4 - 586 * (M : ℤ) ^ 5 - 18 * (M : ℤ) ^ 6) * i25 + (102816 + 107424 * (M : ℤ) + 43656 * (M : ℤ) ^ 2 + 8656 * (M : ℤ) ^ 3 + 840 * (M : ℤ) ^ 4 + 32 * (M : ℤ) ^ 5) * i26 + (388080 + 492156 * (M : ℤ) + 255308 * (M : ℤ) ^ 2 + 69455 * (M : ℤ) ^ 3 + 10465 * (M : ℤ) ^ 4 + 829 * (M : ℤ) ^ 5 + 27 * (M : ℤ) ^ 6) * i27 + (-524160 - 650952 * (M : ℤ) - 329774 * (M : ℤ) ^ 2 - 87385 * (M : ℤ) ^ 3 - 12795 * (M : ℤ) ^ 4 - 983 * (M : ℤ) ^ 5 - 31 * (M : ℤ) ^ 6) * i28 + (189000 + 239310 * (M : ℤ) + 123927 * (M : ℤ) ^ 2 + 33650 * (M : ℤ) ^ 3 + 5060 * (M : ℤ) ^ 4 + 400 * (M : ℤ) ^ 5 + 13 * (M : ℤ) ^ 6) * i29 + (-161280 - 196416 * (M : ℤ) - 97232 * (M : ℤ) ^ 2 - 25080 * (M : ℤ) ^ 3 - 3560 * (M : ℤ) ^ 4 - 264 * (M : ℤ) ^ 5 - 8 * (M : ℤ) ^ 6) * i30 + (33600 + 49040 * (M : ℤ) + 28384 * (M : ℤ) ^ 2 + 8444 * (M : ℤ) ^ 3 + 1372 * (M : ℤ) ^ 4 + 116 * (M : ℤ) ^ 5 + 4 * (M : ℤ) ^ 6) * i31 + (6720 + 8464 * (M : ℤ) + 3984 * (M : ℤ) ^ 2 + 892 * (M : ℤ) ^ 3 + 96 * (M : ℤ) ^ 4 + 4 * (M : ℤ) ^ 5) * i32 + (-32760 - 33282 * (M : ℤ) - 13151 * (M : ℤ) ^ 2 - 2541 * (M : ℤ) ^ 3 - 241 * (M : ℤ) ^ 4 - 9 * (M : ℤ) ^ 5) * i33 + (-5040 - 10548 * (M : ℤ) - 7858 * (M : ℤ) ^ 2 - 2840 * (M : ℤ) ^ 3 - 540 * (M : ℤ) ^ 4 - 52 * (M : ℤ) ^ 5 - 2 * (M : ℤ) ^ 6) * i34 + (-5880 - 2786 * (M : ℤ) + 233 * (M : ℤ) ^ 2 + 311 * (M : ℤ) ^ 3 + 55 * (M : ℤ) ^ 4 + 3 * (M : ℤ) ^ 5) * i35 + (5040 + 10548 * (M : ℤ) + 7858 * (M : ℤ) ^ 2 + 2840 * (M : ℤ) ^ 3 + 540 * (M : ℤ) ^ 4 + 52 * (M : ℤ) ^ 5 + 2 * (M : ℤ) ^ 6) * i36 + (52920 + 80514 * (M : ℤ) + 49461 * (M : ℤ) ^ 2 + 15720 * (M : ℤ) ^ 3 + 2730 * (M : ℤ) ^ 4 + 246 * (M : ℤ) ^ 5 + 9 * (M : ℤ) ^ 6) * i37 + (-12600 - 18810 * (M : ℤ) - 11383 * (M : ℤ) ^ 2 - 3575 * (M : ℤ) ^ 3 - 615 * (M : ℤ) ^ 4 - 55 * (M : ℤ) ^ 5 - 2 * (M : ℤ) ^ 6) * i38 + (27720 + 42894 * (M : ℤ) + 26695 * (M : ℤ) ^ 2 + 8570 * (M : ℤ) ^ 3 + 1500 * (M : ℤ) ^ 4 + 136 * (M : ℤ) ^ 5 + 5 * (M : ℤ) ^ 6) * i39 + (-20160 - 27072 * (M : ℤ) - 14908 * (M : ℤ) ^ 2 - 4310 * (M : ℤ) ^ 3 - 690 * (M : ℤ) ^ 4 - 58 * (M : ℤ) ^ 5 - 2 * (M : ℤ) ^ 6) * i40 + (2520 + 5274 * (M : ℤ) + 3929 * (M : ℤ) ^ 2 + 1420 * (M : ℤ) ^ 3 + 270 * (M : ℤ) ^ 4 + 26 * (M : ℤ) ^ 5 + (M : ℤ) ^ 6) * i41 + (-6720 - 8464 * (M : ℤ) - 3984 * (M : ℤ) ^ 2 - 892 * (M : ℤ) ^ 3 - 96 * (M : ℤ) ^ 4 - 4 * (M : ℤ) ^ 5) * i42 + (30240 + 48168 * (M : ℤ) + 30624 * (M : ℤ) ^ 2 + 9990 * (M : ℤ) ^ 3 + 1770 * (M : ℤ) ^ 4 + 162 * (M : ℤ) ^ 5 + 6 * (M : ℤ) ^ 6) * i43 + (-11760 - 13972 * (M : ℤ) - 6334 * (M : ℤ) ^ 2 - 1382 * (M : ℤ) ^ 3 - 146 * (M : ℤ) ^ 4 - 6 * (M : ℤ) ^ 5) * i44 + (-30240 - 48168 * (M : ℤ) - 30624 * (M : ℤ) ^ 2 - 9990 * (M : ℤ) ^ 3 - 1770 * (M : ℤ) ^ 4 - 162 * (M : ℤ) ^ 5 - 6 * (M : ℤ) ^ 6) * i45 + (45360 + 72252 * (M : ℤ) + 45936 * (M : ℤ) ^ 2 + 14985 * (M : ℤ) ^ 3 + 2655 * (M : ℤ) ^ 4 + 243 * (M : ℤ) ^ 5 + 9 * (M : ℤ) ^ 6) * i46 + (-15120 - 24084 * (M : ℤ) - 15312 * (M : ℤ) ^ 2 - 4995 * (M : ℤ) ^ 3 - 885 * (M : ℤ) ^ 4 - 81 * (M : ℤ) ^ 5 - 3 * (M : ℤ) ^ 6) * i47 + (15120 + 24084 * (M : ℤ) + 15312 * (M : ℤ) ^ 2 + 4995 * (M : ℤ) ^ 3 + 885 * (M : ℤ) ^ 4 + 81 * (M : ℤ) ^ 5 + 3 * (M : ℤ) ^ 6) * i48 + (5040 + 5508 * (M : ℤ) + 2350 * (M : ℤ) ^ 2 + 490 * (M : ℤ) ^ 3 + 50 * (M : ℤ) ^ 4 + 2 * (M : ℤ) ^ 5) * i49 + (2520 + 2754 * (M : ℤ) + 1175 * (M : ℤ) ^ 2 + 245 * (M : ℤ) ^ 3 + 25 * (M : ℤ) ^ 4 + (M : ℤ) ^ 5) * i50

end OMA.P

theorem OMA.solution : type_of% @OMA.S_oeis_a026085.main :=
  OMA.P.part0
