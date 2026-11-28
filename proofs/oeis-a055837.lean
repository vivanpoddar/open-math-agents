import OMAStatements.S_oeis_a055837
import Mathlib

open OMA.S_oeis_a055837 PowerSeries

namespace OMA.P

/-- the inverse of 1 - X - X^2 -/
noncomputable def q : ℚ⟦X⟧ := (1 - X - X ^ 2 : ℚ⟦X⟧)⁻¹

lemma pq : (1 - X - X ^ 2 : ℚ⟦X⟧) * q = 1 := by
  unfold q
  apply PowerSeries.mul_inv_cancel
  simp

/-- coefficients of the powers of q -/
noncomputable def c (m j : ℕ) : ℚ := coeff j (q ^ m)

lemma cBk (m k : ℕ) : c m k = c (m + 1) k - (if 1 ≤ k then c (m + 1) (k - 1) else 0)
    - (if 2 ≤ k then c (m + 1) (k - 2) else 0) := by
  unfold c
  have e : q ^ m = q ^ (m + 1) - q ^ (m + 1) * X ^ 1 - q ^ (m + 1) * X ^ 2 := by
    rw [pow_succ]
    linear_combination (-(q ^ m)) * pq
  conv_lhs => rw [e]
  simp only [map_sub, coeff_mul_X_pow']

lemma dOfNat (m : ℕ) [m.AtLeastTwo] : derivative ℚ (ofNat(m) : PowerSeries ℚ) = 0 := by
  rw [← Nat.cast_ofNat (R := PowerSeries ℚ)]
  exact Derivation.map_natCast _ _

lemma dq : derivative ℚ q = (1 + 2 * X) * q ^ 2 := by
  have h := congrArg (derivative ℚ) pq
  simp only [map_sub, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul, nsmul_eq_mul,
    Derivation.map_one_eq_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, zero_sub] at h
  linear_combination (-(derivative ℚ q)) * pq + q * h

lemma dqm (m : ℕ) : derivative ℚ (q ^ m) = C (m : ℚ) * ((1 + 2 * X) * q ^ (m + 1)) := by
  rcases m with _ | k
  · simp
  · rw [Derivation.leibniz_pow, dq]
    simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
    rw [← map_natCast (C (R := ℚ)) (k + 1)]
    ring

lemma cAk (m k : ℕ) : ((k : ℚ) + 1) * c m (k + 1)
    = (m : ℚ) * (c (m + 1) k + 2 * (if 1 ≤ k then c (m + 1) (k - 1) else 0)) := by
  have h := congrArg (coeff k) (dqm m)
  have e : (1 + 2 * X) * q ^ (m + 1) = q ^ (m + 1) + C (2 : ℚ) * (q ^ (m + 1) * X ^ 1) := by
    simp only [map_ofNat]
    ring
  rw [coeff_derivative, e, coeff_C_mul, map_add, coeff_C_mul, coeff_mul_X_pow'] at h
  unfold c
  linear_combination h

/-- coefficients with integer index (zero for negative index) -/
noncomputable def cz (m : ℕ) (j : ℤ) : ℚ := if 0 ≤ j then c m j.toNat else 0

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

lemma zB (L : ℕ) (j : ℤ) : cz L j = cz (L + 1) j - cz (L + 1) (j - 1) - cz (L + 1) (j - 2) := by
  rcases lt_or_ge j 0 with h | h
  · rw [cz_neg L j h, cz_neg (L + 1) j h, cz_neg (L + 1) (j - 1) (by omega), cz_neg (L + 1) (j - 2) (by omega)]
    ring
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [cz_nat, cz_nat, cz_shift (L + 1) k 1 ((k : ℤ) - 1) (by push_cast; ring),
      cz_shift (L + 1) k 2 ((k : ℤ) - 2) (by push_cast; ring)]
    exact cBk L k

lemma zA (L : ℕ) (j : ℤ) :
    ((j : ℚ) + 1) * cz L (j + 1) = (L : ℚ) * (cz (L + 1) j + 2 * cz (L + 1) (j - 1)) := by
  rcases lt_or_ge j 0 with h | h
  · rcases eq_or_lt_of_le (show j + 1 ≤ 0 by omega) with h1 | h1
    · have h2 : ((j : ℚ) + 1) = 0 := by exact_mod_cast h1
      rw [cz_neg (L + 1) j h, cz_neg (L + 1) (j - 1) (by omega), h2]
      ring
    · rw [cz_neg L (j + 1) h1, cz_neg (L + 1) j h, cz_neg (L + 1) (j - 1) (by omega)]
      ring
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [cz_e L (k + 1) ((k : ℤ) + 1) (by push_cast; ring), cz_nat,
      cz_shift (L + 1) k 1 ((k : ℤ) - 1) (by push_cast; ring)]
    have h3 := cAk L k
    push_cast
    linear_combination h3

lemma zB' (L L' : ℕ) (j j1 j2 : ℤ) (hL : L' = L + 1) (h1 : j1 = j - 1) (h2 : j2 = j - 2) :
    cz L j = cz L' j - cz L' j1 - cz L' j2 := by
  subst hL h1 h2
  exact zB L j

lemma zA' (L L' : ℕ) (Lq jq : ℚ) (j j0 j1 : ℤ) (hL : L' = L + 1) (hLq : Lq = L) (hjq : jq = (j : ℚ) + 1)
    (h0 : j0 = j + 1) (h1 : j1 = j - 1) : jq * cz L j0 = Lq * (cz L' j + 2 * cz L' j1) := by
  subst hL hLq hjq h0 h1
  exact zA L j

/-- column generating functions of the triangle -/
noncomputable def Dc (k : ℕ) : ℚ⟦X⟧ := mk fun N => (T N k : ℚ)

lemma T_rec0 (N : ℕ) : T (N + 2) 0 = T (N + 1) 0 + T N 0 := by rw [T]; simp

lemma T_rec (N k : ℕ) : T (N + 2) (k + 1) = T (N + 1) k + T (N + 1) (k + 1) + T N (k + 1) := by rw [T]; simp

lemma T0 (k : ℕ) : T 0 k = if k = 0 then 1 else 0 := by rw [T]

lemma T1 (k : ℕ) : T 1 k = if k = 0 then 1 else 0 := by rw [T]

lemma coeff_p0 (F : ℚ⟦X⟧) : coeff 0 ((1 - X - X ^ 2) * F) = coeff 0 F := by
  simp

lemma coeff_p1 (F : ℚ⟦X⟧) : coeff 1 ((1 - X - X ^ 2) * F) = coeff 1 F - coeff 0 F := by
  have e : (1 - X - X ^ 2 : ℚ⟦X⟧) * F = F - F * X ^ 1 - F * X ^ 2 := by ring
  rw [e]
  simp only [map_sub, coeff_mul_X_pow']
  simp

lemma coeff_p2 (F : ℚ⟦X⟧) (N : ℕ) :
    coeff (N + 2) ((1 - X - X ^ 2) * F) = coeff (N + 2) F - coeff (N + 1) F - coeff N F := by
  have e : (1 - X - X ^ 2 : ℚ⟦X⟧) * F = F - F * X ^ 1 - F * X ^ 2 := by ring
  rw [e]
  simp only [map_sub, coeff_mul_X_pow']
  simp

lemma pD0 : (1 - X - X ^ 2 : ℚ⟦X⟧) * Dc 0 = 1 := by
  ext N
  rcases N with _ | _ | N
  · rw [coeff_p0]
    simp [Dc, T0]
  · rw [coeff_p1]
    simp [Dc, T0, T1]
  · rw [coeff_p2]
    simp only [Dc, coeff_mk, T_rec0]
    push_cast
    simp [coeff_one]

lemma pD1 : (1 - X - X ^ 2 : ℚ⟦X⟧) * Dc 1 = X * Dc 0 - X := by
  ext N
  rcases N with _ | _ | N
  · rw [coeff_p0]
    simp [Dc, T0]
  · rw [coeff_p1]
    simp [Dc, T0, T1, coeff_X]
  · rw [coeff_p2, map_sub, coeff_succ_X_mul, show coeff (N + 1 + 1) (X : ℚ⟦X⟧) = 0 by simp [coeff_X]]
    simp only [Dc, coeff_mk, T_rec]
    push_cast
    ring

lemma pDk (k : ℕ) : (1 - X - X ^ 2 : ℚ⟦X⟧) * Dc (k + 1 + 1) = X * Dc (k + 1) := by
  ext N
  rcases N with _ | _ | N
  · rw [coeff_p0]
    simp [Dc, T0]
  · rw [coeff_p1]
    simp [Dc, T0, T1]
  · rw [coeff_p2, coeff_succ_X_mul]
    simp only [Dc, coeff_mk, T_rec]
    push_cast
    ring

lemma D0 : Dc 0 = q := by
  linear_combination q * pD0 - (Dc 0) * pq

lemma D1 : Dc 1 = X * q ^ 2 - X * q := by
  have h := pD1
  rw [D0] at h
  linear_combination q * h - (Dc 1) * pq

lemma Dk (k : ℕ) : Dc (k + 1) = X ^ (k + 1) * q ^ (k + 1 + 1) - X ^ (k + 1) * q ^ (k + 1) := by
  induction k with
  | zero =>
    rw [D1]
    ring
  | succ k ih =>
    have h := pDk k
    rw [ih] at h
    linear_combination q * h - (Dc (k + 1 + 1)) * pq

lemma a_eq (n : ℕ) : (a n : ℚ) = cz (n + 1) ((n : ℤ) + 3) - cz n ((n : ℤ) + 3) := by
  unfold a
  rw [Int.cast_natCast]
  rcases n with _ | k
  · have h : (T (2 * 0 + 3) 0 : ℚ) = coeff 3 (Dc 0) := by simp [Dc]
    rw [h, D0, cz_e 1 3 _ (by norm_num), cz_e 0 3 _ (by norm_num)]
    unfold c
    simp [coeff_one]
  · have h : (T (2 * (k + 1) + 3) (k + 1) : ℚ) = coeff (2 * (k + 1) + 3) (Dc (k + 1)) := by simp [Dc]
    rw [h, Dk, cz_e (k + 1 + 1) (k + 1 + 3) _ (by push_cast; ring),
      cz_e (k + 1) (k + 1 + 3) _ (by push_cast; ring)]
    unfold c
    rw [map_sub, show 2 * (k + 1) + 3 = (k + 1 + 3) + (k + 1) by ring, coeff_X_pow_mul, coeff_X_pow_mul]

lemma a_eq' (n L1 : ℕ) (j : ℤ) (hL : L1 = n + 1) (hj : j = (n : ℤ) + 3) :
    (a n : ℚ) = cz L1 j - cz n j := by
  subst hL hj
  exact a_eq n

end OMA.P

set_option maxRecDepth 8000 in
open OMA.P in
theorem OMA.solution : type_of% @OMA.S_oeis_a055837.main := by
  intro n hn
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 2 := ⟨n - 2, by omega⟩
  have t1 : M + 2 - 1 = M + 1 := by omega
  have t2 : M + 2 - 2 = M := by omega
  rw [t1, t2]
  have key : 5 * ((M : ℚ) + 2) * (((M : ℚ) + 2) + 2) * (11 * ((M : ℚ) + 2) - 4) * (a (M + 2) : ℚ)
      + (-242 * ((M : ℚ) + 2) ^ 3 - 330 * ((M : ℚ) + 2) ^ 2 + 29 * ((M : ℚ) + 2) + 42) * (a (M + 1) : ℚ)
      - 3 * (3 * ((M : ℚ) + 2) - 1) * (11 * ((M : ℚ) + 2) + 7) * (3 * ((M : ℚ) + 2) - 2) * (a M : ℚ) = 0 := by
    have a0 : (a (M + 2) : ℚ) = cz (M + 3) ((M : ℤ) + 5) - cz (M + 2) ((M : ℤ) + 5) :=
      a_eq' (M + 2) (M + 3) _ (by omega) (by push_cast; ring)
    have a1 : (a (M + 1) : ℚ) = cz (M + 2) ((M : ℤ) + 4) - cz (M + 1) ((M : ℤ) + 4) :=
      a_eq' (M + 1) (M + 2) _ (by omega) (by push_cast; ring)
    have a2 : (a M : ℚ) = cz (M + 1) ((M : ℤ) + 3) - cz M ((M : ℤ) + 3) :=
      a_eq' M (M + 1) _ (by omega) (by push_cast; ring)
    rw [a0, a1, a2]
    have i0 := zA' (M + 3) (M + 4) ((M : ℚ) + 3) ((M : ℚ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 3) ((M : ℤ) + 1) (by omega) (by push_cast; ring) (by push_cast; ring) (by ring) (by ring)
    have i1 := zB' (M + 3) (M + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (by omega) (by ring) (by ring)
    have i2 := zA' (M + 3) (M + 4) ((M : ℚ) + 3) ((M : ℚ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 4) ((M : ℤ) + 2) (by omega) (by push_cast; ring) (by push_cast; ring) (by ring) (by ring)
    have i3 := zB' (M + 3) (M + 4) ((M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) (by omega) (by ring) (by ring)
    have i4 := zA' (M + 3) (M + 4) ((M : ℚ) + 3) ((M : ℚ) + 5) ((M : ℤ) + 4) ((M : ℤ) + 5) ((M : ℤ) + 3) (by omega) (by push_cast; ring) (by push_cast; ring) (by ring) (by ring)
    have i5 := zA' (M + 2) (M + 3) ((M : ℚ) + 2) ((M : ℚ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 3) ((M : ℤ) + 1) (by omega) (by push_cast; ring) (by push_cast; ring) (by ring) (by ring)
    have i6 := zB' (M + 2) (M + 3) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (by omega) (by ring) (by ring)
    have i7 := zA' (M + 2) (M + 3) ((M : ℚ) + 2) ((M : ℚ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 4) ((M : ℤ) + 2) (by omega) (by push_cast; ring) (by push_cast; ring) (by ring) (by ring)
    have i8 := zB' (M + 2) (M + 3) ((M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) (by omega) (by ring) (by ring)
    have i9 := zA' (M + 2) (M + 3) ((M : ℚ) + 2) ((M : ℚ) + 5) ((M : ℤ) + 4) ((M : ℤ) + 5) ((M : ℤ) + 3) (by omega) (by push_cast; ring) (by push_cast; ring) (by ring) (by ring)
    have i10 := zA' (M + 1) (M + 2) ((M : ℚ) + 1) ((M : ℚ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 3) ((M : ℤ) + 1) (by omega) (by push_cast; ring) (by push_cast; ring) (by ring) (by ring)
    have i11 := zB' (M + 1) (M + 2) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (by omega) (by ring) (by ring)
    have i12 := zA' (M + 1) (M + 2) ((M : ℚ) + 1) ((M : ℚ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 4) ((M : ℤ) + 2) (by omega) (by push_cast; ring) (by push_cast; ring) (by ring) (by ring)
    have i13 := zB' (M + 1) (M + 2) ((M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) (by omega) (by ring) (by ring)
    have i14 := zA' M (M + 1) (M : ℚ) ((M : ℚ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 3) ((M : ℤ) + 1) (by omega) (by push_cast; ring) (by push_cast; ring) (by ring) (by ring)
    have i15 := zB' M (M + 1) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (by omega) (by ring) (by ring)
    have i16 := zA' M (M + 1) (M : ℚ) ((M : ℚ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 4) ((M : ℤ) + 2) (by omega) (by push_cast; ring) (by push_cast; ring) (by ring) (by ring)
    have i17 := zB' M (M + 1) ((M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) (by omega) (by ring) (by ring)
    have hden : (5 + 6 * (M : ℚ) + (M : ℚ) ^ 2 : ℚ) ≠ 0 := by positivity
    refine (mul_eq_zero.mp (?_ : (5 + 6 * (M : ℚ) + (M : ℚ) ^ 2 : ℚ) * _ = 0)).resolve_left hden
    linear_combination (-720 - 1700 * (M : ℚ) - 1400 * (M : ℚ) ^ 2 - 475 * (M : ℚ) ^ 3 - 55 * (M : ℚ) ^ 4) * i0 + (-4320 - 11640 * (M : ℚ) - 11800 * (M : ℚ) ^ 2 - 5650 * (M : ℚ) ^ 3 - 1280 * (M : ℚ) ^ 4 - 110 * (M : ℚ) ^ 5) * i1 + (-720 - 1700 * (M : ℚ) - 1400 * (M : ℚ) ^ 2 - 475 * (M : ℚ) ^ 3 - 55 * (M : ℚ) ^ 4) * i2 + (-2160 - 5820 * (M : ℚ) - 5900 * (M : ℚ) ^ 2 - 2825 * (M : ℚ) ^ 3 - 640 * (M : ℚ) ^ 4 - 55 * (M : ℚ) ^ 5) * i3 + (720 + 1700 * (M : ℚ) + 1400 * (M : ℚ) ^ 2 + 475 * (M : ℚ) ^ 3 + 55 * (M : ℚ) ^ 4) * i4 + (-1080 - 2226 * (M : ℚ) - 1497 * (M : ℚ) ^ 2 - 384 * (M : ℚ) ^ 3 - 33 * (M : ℚ) ^ 4) * i5 + (-4320 - 11064 * (M : ℚ) - 10440 * (M : ℚ) ^ 2 - 4530 * (M : ℚ) ^ 3 - 900 * (M : ℚ) ^ 4 - 66 * (M : ℚ) ^ 5) * i6 + (-1440 - 2968 * (M : ℚ) - 1996 * (M : ℚ) ^ 2 - 512 * (M : ℚ) ^ 3 - 44 * (M : ℚ) ^ 4) * i7 + (-3600 - 9220 * (M : ℚ) - 8700 * (M : ℚ) ^ 2 - 3775 * (M : ℚ) ^ 3 - 750 * (M : ℚ) ^ 4 - 55 * (M : ℚ) ^ 5) * i8 + (-720 - 1700 * (M : ℚ) - 1400 * (M : ℚ) ^ 2 - 475 * (M : ℚ) ^ 3 - 55 * (M : ℚ) ^ 4) * i9 + (-1740 - 2313 * (M : ℚ) - 1033 * (M : ℚ) ^ 2 - 183 * (M : ℚ) ^ 3 - 11 * (M : ℚ) ^ 4) * i10 + (-3480 - 8106 * (M : ℚ) - 6692 * (M : ℚ) ^ 2 - 2432 * (M : ℚ) ^ 3 - 388 * (M : ℚ) ^ 4 - 22 * (M : ℚ) ^ 5) * i11 + (2340 + 4323 * (M : ℚ) + 2796 * (M : ℚ) ^ 2 + 735 * (M : ℚ) ^ 3 + 66 * (M : ℚ) ^ 4) * i12 + (6420 + 17379 * (M : ℚ) + 17584 * (M : ℚ) ^ 2 + 8278 * (M : ℚ) ^ 3 + 1796 * (M : ℚ) ^ 4 + 143 * (M : ℚ) ^ 5) * i13 + (2900 + 5595 * (M : ℚ) + 3793 * (M : ℚ) ^ 2 + 1053 * (M : ℚ) ^ 3 + 99 * (M : ℚ) ^ 4) * i14 + (5800 * (M : ℚ) + 11190 * (M : ℚ) ^ 2 + 7586 * (M : ℚ) ^ 3 + 2106 * (M : ℚ) ^ 4 + 198 * (M : ℚ) ^ 5) * i15 + (725 * (M : ℚ) + 855 * (M : ℚ) ^ 2 + 307 * (M : ℚ) ^ 3 + 33 * (M : ℚ) ^ 4) * i16 + (-2900 * (M : ℚ) - 4145 * (M : ℚ) ^ 2 - 2083 * (M : ℚ) ^ 3 - 439 * (M : ℚ) ^ 4 - 33 * (M : ℚ) ^ 5) * i17
  exact_mod_cast key
