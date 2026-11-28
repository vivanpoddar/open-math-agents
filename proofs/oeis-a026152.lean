import OMAStatements.S_oeis_a026152
import Mathlib

open OMA.S_oeis_a026152 Polynomial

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


lemma cz0 (j : ℤ) : cz 0 j = if j = 0 then 1 else 0 := by
  rcases lt_or_ge j 0 with h | h
  · rw [cz_neg _ _ h, if_neg (by omega)]
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [cz_nat]
    unfold c
    rcases k with _ | k
    · simp
    · rw [if_neg (by omega)]
      simp [coeff_one]

lemma cz_big : ∀ (L : ℕ) (j : ℤ), 2 * (L : ℤ) < j → cz L j = 0 := by
  intro L
  induction L with
  | zero =>
    intro j h
    rw [cz0, if_neg (by push_cast at h; omega)]
  | succ L ih =>
    intro j h
    rw [zB L j, ih j (by push_cast at h; omega), ih (j - 1) (by push_cast at h; omega),
      ih (j - 2) (by push_cast at h; omega)]
    ring

lemma cz_zero_idx (L : ℕ) : cz L 0 = 1 := by
  induction L with
  | zero => rw [cz0, if_pos rfl]
  | succ L ih =>
    rw [zB L 0, ih, cz_neg L (0 - 1) (by norm_num), cz_neg L (0 - 2) (by norm_num)]
    ring

lemma cz_one_idx (L : ℕ) : cz L 1 = L := by
  induction L with
  | zero =>
    rw [cz0, if_neg (by norm_num)]
    simp
  | succ L ih =>
    rw [zB L 1, ih, show (1 : ℤ) - 1 = 0 by norm_num, cz_zero_idx, cz_neg L (1 - 2) (by norm_num)]
    push_cast
    ring

/-- the reflected combination giving the entries of the truncated array -/
noncomputable def Rf (L : ℕ) (k : ℤ) : ℤ :=
  cz L k + cz L (k - 2) - cz L (2 * (L : ℤ) + 8 - k) - cz L (2 * (L : ℤ) + 6 - k)

lemma Rf_succ (L : ℕ) (k : ℤ) : Rf (L + 1) k = Rf L k + Rf L (k - 1) + Rf L (k - 2) := by
  unfold Rf
  rw [zB L k, zB L (k - 2),
    zB' L (L + 1) (2 * ((L + 1 : ℕ) : ℤ) + 8 - k) (2 * (L : ℤ) + 8 - (k - 1)) (2 * (L : ℤ) + 8 - k) rfl
      (by push_cast; ring) (by push_cast; ring),
    zB' L (L + 1) (2 * ((L + 1 : ℕ) : ℤ) + 6 - k) (2 * (L : ℤ) + 6 - (k - 1)) (2 * (L : ℤ) + 6 - k) rfl
      (by push_cast; ring) (by push_cast; ring)]
  rw [show (2 * ((L + 1 : ℕ) : ℤ) + 8 - k) = 2 * (L : ℤ) + 8 - (k - 2) by push_cast; ring,
    show (2 * ((L + 1 : ℕ) : ℤ) + 6 - k) = 2 * (L : ℤ) + 6 - (k - 2) by push_cast; ring,
    show k - 2 - 1 = k - 1 - 2 by ring]
  ring

lemma Rf_top (L : ℕ) (k : ℤ) (hk : k = (L : ℤ) + 4) : Rf L k = 0 := by
  subst hk
  unfold Rf
  rw [show 2 * (L : ℤ) + 8 - ((L : ℤ) + 4) = (L : ℤ) + 4 by ring,
    show 2 * (L : ℤ) + 6 - ((L : ℤ) + 4) = (L : ℤ) + 4 - 2 by ring]
  ring

lemma Rf_zero (L : ℕ) : Rf L 0 = 1 := by
  unfold Rf
  rw [cz_zero_idx, cz_neg L (0 - 2) (by norm_num), cz_big L (2 * (L : ℤ) + 8 - 0) (by omega),
    cz_big L (2 * (L : ℤ) + 6 - 0) (by omega)]
  ring

lemma Rf_one (L : ℕ) : Rf L 1 = L := by
  unfold Rf
  rw [cz_one_idx, cz_neg L (1 - 2) (by norm_num), cz_big L (2 * (L : ℤ) + 8 - 1) (by omega),
    cz_big L (2 * (L : ℤ) + 6 - 1) (by omega)]
  ring

lemma T_succ (m k : ℕ) : T (m + 3) k =
    if m + 5 < k then 0
    else if k = 0 then 1
    else if k = 1 then m + 2
    else if k = m + 5 then T (m + 2) (m + 3) + T (m + 2) (m + 4)
    else T (m + 2) (k - 2) + T (m + 2) (k - 1) + T (m + 2) k := by
  rw [T]

lemma T_eq : ∀ (m k : ℕ), k ≤ m + 5 → (T (m + 2) k : ℤ) = Rf (m + 1) k := by
  intro m
  induction m with
  | zero =>
    intro k hk
    have e : Rf 1 (k : ℤ) = (if (k : ℤ) = 0 then 1 else 0) + (if (k : ℤ) - 1 = 0 then 1 else 0)
        + (if (k : ℤ) - 2 = 0 then 1 else 0) + ((if (k : ℤ) - 2 = 0 then 1 else 0)
        + (if (k : ℤ) - 2 - 1 = 0 then 1 else 0) + (if (k : ℤ) - 2 - 2 = 0 then 1 else 0))
        - ((if 2 * ((1 : ℕ) : ℤ) + 8 - (k : ℤ) = 0 then 1 else 0) + (if 2 * ((1 : ℕ) : ℤ) + 8 - (k : ℤ) - 1 = 0 then 1 else 0)
        + (if 2 * ((1 : ℕ) : ℤ) + 8 - (k : ℤ) - 2 = 0 then 1 else 0))
        - ((if 2 * ((1 : ℕ) : ℤ) + 6 - (k : ℤ) = 0 then 1 else 0) + (if 2 * ((1 : ℕ) : ℤ) + 6 - (k : ℤ) - 1 = 0 then 1 else 0)
        + (if 2 * ((1 : ℕ) : ℤ) + 6 - (k : ℤ) - 2 = 0 then 1 else 0)) := by
      unfold Rf
      rw [zB 0, zB 0, zB 0, zB 0]
      simp only [cz0]
    rw [show (0 : ℕ) + 1 = 1 from rfl, e]
    interval_cases k <;> simp [T]
  | succ m ih =>
    intro k hk
    rw [T_succ]
    by_cases h1 : m + 5 < k
    · rw [if_pos h1]
      exact (Rf_top (m + 1 + 1) k (by push_cast; omega)).symm
    · rw [if_neg h1]
      by_cases h2 : k = 0
      · subst h2
        rw [if_pos rfl]
        exact_mod_cast (Rf_zero (m + 1 + 1)).symm
      · rw [if_neg h2]
        by_cases h3 : k = 1
        · subst h3
          rw [if_pos rfl]
          have := Rf_one (m + 1 + 1)
          push_cast at this ⊢
          linarith
        · rw [if_neg h3]
          by_cases h4 : k = m + 5
          · subst h4
            rw [if_pos rfl]
            have r := Rf_succ (m + 1) ((m + 5 : ℕ) : ℤ)
            have z := Rf_top (m + 1) ((m + 5 : ℕ) : ℤ) (by push_cast; ring)
            have i3 := ih (m + 3) (by omega)
            have i4 := ih (m + 4) (by omega)
            rw [show (((m + 5 : ℕ) : ℤ) - 1) = ((m + 4 : ℕ) : ℤ) by push_cast; ring,
              show (((m + 5 : ℕ) : ℤ) - 2) = ((m + 3 : ℕ) : ℤ) by push_cast; ring] at r
            rw [Nat.cast_add, i3, i4, r, z]
            ring
          · rw [if_neg h4]
            have r := Rf_succ (m + 1) (k : ℤ)
            have i0 := ih k (by omega)
            have i1 := ih (k - 1) (by omega)
            have i2 := ih (k - 2) (by omega)
            rw [show ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) by push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring,
              show ((k : ℤ) - 2) = ((k - 2 : ℕ) : ℤ) by push_cast [Nat.cast_sub (by omega : 2 ≤ k)]; ring] at r
            push_cast [i0, i1, i2]
            linarith

lemma a_eq' (m : ℕ) (j0 j1 j2 j3 : ℤ) (hm : 1 ≤ m) (hs : 1 ≤ m + 1) (h0 : j0 = (m : ℤ) + 1 - 1)
    (h1 : j1 = (m : ℤ) - 1 - 1) (h2 : j2 = (m : ℤ) + 7 + 1) (h3 : j3 = (m : ℤ) + 5 + 1) :
    ((a (m + 1) : ℕ) : ℤ) = cz m j0 + cz m j1 - cz m j2 - cz m j3 := by
  subst h0 h1 h2 h3
  obtain ⟨L, rfl⟩ : ∃ L, m = L + 1 := ⟨m - 1, by omega⟩
  have h := T_eq L (L + 2 - 1) (by omega)
  have e : a (L + 1 + 1) = T (L + 2) (L + 2 - 1) := rfl
  rw [e, h]
  unfold Rf
  rw [Nat.cast_sub (by omega : 1 ≤ L + 2)]
  push_cast
  ring_nf

set_option maxHeartbeats 12800000 in
set_option maxRecDepth 8000 in
lemma part0 : ∀ n : ℕ, 6 ≤ n →
      -((n : ℤ) + 7) * (31 * (n : ℤ) - 87) * (a n : ℤ) + (164 * (n : ℤ) ^ 2 + 313 * (n : ℤ) - 2115) * (a (n - 1) : ℤ) + (-182 * (n : ℤ) ^ 2 + 229 * (n : ℤ) + 891) * (a (n - 2) : ℤ) + (-164 * (n : ℤ) ^ 2 + 59 * (n : ℤ) + 519) * (a (n - 3) : ℤ) + 3 * (71 * (n : ℤ) - 104) * ((n : ℤ) - 3) * (a (n - 4) : ℤ) = 0 := by
  intro n hn
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 6 := ⟨n - 6, by omega⟩
  have t1 : M + 6 - 1 = M + 5 := by omega
  have t2 : M + 6 - 2 = M + 4 := by omega
  have t3 : M + 6 - 3 = M + 3 := by omega
  have t4 : M + 6 - 4 = M + 2 := by omega
  simp only [t1, t2, t3, t4]
  have a0 : ((a (M + 6) : ℕ) : ℤ) = cz (M + 5) ((M : ℤ) + 5) + cz (M + 5) ((M : ℤ) + 3) - cz (M + 5) ((M : ℤ) + 13) - cz (M + 5) ((M : ℤ) + 11) :=
    a_eq' (M + 5) _ _ _ _ (by omega) (by omega) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  have a1 : ((a (M + 5) : ℕ) : ℤ) = cz (M + 4) ((M : ℤ) + 4) + cz (M + 4) ((M : ℤ) + 2) - cz (M + 4) ((M : ℤ) + 12) - cz (M + 4) ((M : ℤ) + 10) :=
    a_eq' (M + 4) _ _ _ _ (by omega) (by omega) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  have a2 : ((a (M + 4) : ℕ) : ℤ) = cz (M + 3) ((M : ℤ) + 3) + cz (M + 3) ((M : ℤ) + 1) - cz (M + 3) ((M : ℤ) + 11) - cz (M + 3) ((M : ℤ) + 9) :=
    a_eq' (M + 3) _ _ _ _ (by omega) (by omega) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  have a3 : ((a (M + 3) : ℕ) : ℤ) = cz (M + 2) ((M : ℤ) + 2) + cz (M + 2) (M : ℤ) - cz (M + 2) ((M : ℤ) + 10) - cz (M + 2) ((M : ℤ) + 8) :=
    a_eq' (M + 2) _ _ _ _ (by omega) (by omega) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  have a4 : ((a (M + 2) : ℕ) : ℤ) = cz (M + 1) ((M : ℤ) + 1) + cz (M + 1) ((M : ℤ) - 1) - cz (M + 1) ((M : ℤ) + 9) - cz (M + 1) ((M : ℤ) + 7) :=
    a_eq' (M + 1) _ _ _ _ (by omega) (by omega) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  rw [a0, a1, a2, a3, a4]
  have i0 := zB' (M + 4) (M + 5) ((M : ℤ) + 2) ((M : ℤ) + 1) (M : ℤ) (by omega) (by ring) (by ring)
  have i1 := zB' (M + 4) (M + 5) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (by omega) (by ring) (by ring)
  have i2 := zB' (M + 4) (M + 5) ((M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) (by omega) (by ring) (by ring)
  have i3 := zA' (M + 5) ((M : ℤ) + 5) ((M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) (by push_cast; ring) (by ring) (by ring)
  have i4 := zB' (M + 4) (M + 5) ((M : ℤ) + 5) ((M : ℤ) + 4) ((M : ℤ) + 3) (by omega) (by ring) (by ring)
  have i5 := zA' (M + 5) ((M : ℤ) + 5) ((M : ℤ) + 5) ((M : ℤ) + 4) ((M : ℤ) + 3) (by push_cast; ring) (by ring) (by ring)
  have i6 := zB' (M + 4) (M + 5) ((M : ℤ) + 6) ((M : ℤ) + 5) ((M : ℤ) + 4) (by omega) (by ring) (by ring)
  have i7 := zA' (M + 5) ((M : ℤ) + 5) ((M : ℤ) + 6) ((M : ℤ) + 5) ((M : ℤ) + 4) (by push_cast; ring) (by ring) (by ring)
  have i8 := zB' (M + 4) (M + 5) ((M : ℤ) + 7) ((M : ℤ) + 6) ((M : ℤ) + 5) (by omega) (by ring) (by ring)
  have i9 := zA' (M + 5) ((M : ℤ) + 5) ((M : ℤ) + 7) ((M : ℤ) + 6) ((M : ℤ) + 5) (by push_cast; ring) (by ring) (by ring)
  have i10 := zB' (M + 4) (M + 5) ((M : ℤ) + 8) ((M : ℤ) + 7) ((M : ℤ) + 6) (by omega) (by ring) (by ring)
  have i11 := zA' (M + 5) ((M : ℤ) + 5) ((M : ℤ) + 8) ((M : ℤ) + 7) ((M : ℤ) + 6) (by push_cast; ring) (by ring) (by ring)
  have i12 := zB' (M + 4) (M + 5) ((M : ℤ) + 9) ((M : ℤ) + 8) ((M : ℤ) + 7) (by omega) (by ring) (by ring)
  have i13 := zA' (M + 5) ((M : ℤ) + 5) ((M : ℤ) + 9) ((M : ℤ) + 8) ((M : ℤ) + 7) (by push_cast; ring) (by ring) (by ring)
  have i14 := zB' (M + 4) (M + 5) ((M : ℤ) + 10) ((M : ℤ) + 9) ((M : ℤ) + 8) (by omega) (by ring) (by ring)
  have i15 := zA' (M + 5) ((M : ℤ) + 5) ((M : ℤ) + 10) ((M : ℤ) + 9) ((M : ℤ) + 8) (by push_cast; ring) (by ring) (by ring)
  have i16 := zB' (M + 4) (M + 5) ((M : ℤ) + 11) ((M : ℤ) + 10) ((M : ℤ) + 9) (by omega) (by ring) (by ring)
  have i17 := zA' (M + 5) ((M : ℤ) + 5) ((M : ℤ) + 11) ((M : ℤ) + 10) ((M : ℤ) + 9) (by push_cast; ring) (by ring) (by ring)
  have i18 := zB' (M + 4) (M + 5) ((M : ℤ) + 12) ((M : ℤ) + 11) ((M : ℤ) + 10) (by omega) (by ring) (by ring)
  have i19 := zA' (M + 5) ((M : ℤ) + 5) ((M : ℤ) + 12) ((M : ℤ) + 11) ((M : ℤ) + 10) (by push_cast; ring) (by ring) (by ring)
  have i20 := zA' (M + 5) ((M : ℤ) + 5) ((M : ℤ) + 13) ((M : ℤ) + 12) ((M : ℤ) + 11) (by push_cast; ring) (by ring) (by ring)
  have i21 := zB' (M + 3) (M + 4) ((M : ℤ) + 1) (M : ℤ) ((M : ℤ) - 1) (by omega) (by ring) (by ring)
  have i22 := zB' (M + 3) (M + 4) ((M : ℤ) + 2) ((M : ℤ) + 1) (M : ℤ) (by omega) (by ring) (by ring)
  have i23 := zA' (M + 4) ((M : ℤ) + 4) ((M : ℤ) + 2) ((M : ℤ) + 1) (M : ℤ) (by push_cast; ring) (by ring) (by ring)
  have i24 := zB' (M + 3) (M + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (by omega) (by ring) (by ring)
  have i25 := zA' (M + 4) ((M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (by push_cast; ring) (by ring) (by ring)
  have i26 := zB' (M + 3) (M + 4) ((M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) (by omega) (by ring) (by ring)
  have i27 := zB' (M + 3) (M + 4) ((M : ℤ) + 5) ((M : ℤ) + 4) ((M : ℤ) + 3) (by omega) (by ring) (by ring)
  have i28 := zB' (M + 3) (M + 4) ((M : ℤ) + 6) ((M : ℤ) + 5) ((M : ℤ) + 4) (by omega) (by ring) (by ring)
  have i29 := zB' (M + 3) (M + 4) ((M : ℤ) + 7) ((M : ℤ) + 6) ((M : ℤ) + 5) (by omega) (by ring) (by ring)
  have i30 := zB' (M + 3) (M + 4) ((M : ℤ) + 8) ((M : ℤ) + 7) ((M : ℤ) + 6) (by omega) (by ring) (by ring)
  have i31 := zB' (M + 3) (M + 4) ((M : ℤ) + 9) ((M : ℤ) + 8) ((M : ℤ) + 7) (by omega) (by ring) (by ring)
  have i32 := zB' (M + 3) (M + 4) ((M : ℤ) + 10) ((M : ℤ) + 9) ((M : ℤ) + 8) (by omega) (by ring) (by ring)
  have i33 := zB' (M + 3) (M + 4) ((M : ℤ) + 11) ((M : ℤ) + 10) ((M : ℤ) + 9) (by omega) (by ring) (by ring)
  have i34 := zB' (M + 2) (M + 3) (M : ℤ) ((M : ℤ) - 1) ((M : ℤ) - 2) (by omega) (by ring) (by ring)
  have i35 := zB' (M + 2) (M + 3) ((M : ℤ) + 1) (M : ℤ) ((M : ℤ) - 1) (by omega) (by ring) (by ring)
  have i36 := zA' (M + 3) ((M : ℤ) + 3) ((M : ℤ) + 1) (M : ℤ) ((M : ℤ) - 1) (by push_cast; ring) (by ring) (by ring)
  have i37 := zB' (M + 2) (M + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (M : ℤ) (by omega) (by ring) (by ring)
  have i38 := zA' (M + 3) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (M : ℤ) (by push_cast; ring) (by ring) (by ring)
  have i39 := zB' (M + 2) (M + 3) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (by omega) (by ring) (by ring)
  have i40 := zB' (M + 2) (M + 3) ((M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) (by omega) (by ring) (by ring)
  have i41 := zB' (M + 2) (M + 3) ((M : ℤ) + 5) ((M : ℤ) + 4) ((M : ℤ) + 3) (by omega) (by ring) (by ring)
  have i42 := zB' (M + 2) (M + 3) ((M : ℤ) + 6) ((M : ℤ) + 5) ((M : ℤ) + 4) (by omega) (by ring) (by ring)
  have i43 := zB' (M + 2) (M + 3) ((M : ℤ) + 7) ((M : ℤ) + 6) ((M : ℤ) + 5) (by omega) (by ring) (by ring)
  have i44 := zB' (M + 2) (M + 3) ((M : ℤ) + 8) ((M : ℤ) + 7) ((M : ℤ) + 6) (by omega) (by ring) (by ring)
  have i45 := zB' (M + 2) (M + 3) ((M : ℤ) + 9) ((M : ℤ) + 8) ((M : ℤ) + 7) (by omega) (by ring) (by ring)
  have i46 := zB' (M + 2) (M + 3) ((M : ℤ) + 10) ((M : ℤ) + 9) ((M : ℤ) + 8) (by omega) (by ring) (by ring)
  have i47 := zB' (M + 1) (M + 2) ((M : ℤ) - 1) ((M : ℤ) - 2) ((M : ℤ) - 3) (by omega) (by ring) (by ring)
  have i48 := zB' (M + 1) (M + 2) (M : ℤ) ((M : ℤ) - 1) ((M : ℤ) - 2) (by omega) (by ring) (by ring)
  have i49 := zA' (M + 2) ((M : ℤ) + 2) (M : ℤ) ((M : ℤ) - 1) ((M : ℤ) - 2) (by push_cast; ring) (by ring) (by ring)
  have i50 := zA' (M + 2) ((M : ℤ) + 2) ((M : ℤ) + 1) (M : ℤ) ((M : ℤ) - 1) (by push_cast; ring) (by ring) (by ring)
  have i51 := zB' (M + 1) (M + 2) ((M : ℤ) + 2) ((M : ℤ) + 1) (M : ℤ) (by omega) (by ring) (by ring)
  have i52 := zB' (M + 1) (M + 2) ((M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) (by omega) (by ring) (by ring)
  have i53 := zB' (M + 1) (M + 2) ((M : ℤ) + 5) ((M : ℤ) + 4) ((M : ℤ) + 3) (by omega) (by ring) (by ring)
  have i54 := zB' (M + 1) (M + 2) ((M : ℤ) + 7) ((M : ℤ) + 6) ((M : ℤ) + 5) (by omega) (by ring) (by ring)
  have i55 := zB' (M + 1) (M + 2) ((M : ℤ) + 8) ((M : ℤ) + 7) ((M : ℤ) + 6) (by omega) (by ring) (by ring)
  have i56 := zB' (M + 1) (M + 2) ((M : ℤ) + 9) ((M : ℤ) + 8) ((M : ℤ) + 7) (by omega) (by ring) (by ring)
  have i57 := zA' (M + 1) ((M : ℤ) + 1) ((M : ℤ) - 1) ((M : ℤ) - 2) ((M : ℤ) - 3) (by push_cast; ring) (by ring) (by ring)
  push_cast
  have hden : (5040 + 8028 * (M : ℤ) + 5104 * (M : ℤ) ^ 2 + 1665 * (M : ℤ) ^ 3 + 295 * (M : ℤ) ^ 4 + 27 * (M : ℤ) ^ 5 + (M : ℤ) ^ 6 : ℤ) ≠ 0 := by positivity
  refine (mul_eq_zero.mp (?_ : (5040 + 8028 * (M : ℤ) + 5104 * (M : ℤ) ^ 2 + 1665 * (M : ℤ) ^ 3 + 295 * (M : ℤ) ^ 4 + 27 * (M : ℤ) ^ 5 + (M : ℤ) ^ 6 : ℤ) * _ = 0)).resolve_left hden
  linear_combination (-852816384 - 1678025664 * (M : ℤ) - 1397604912 * (M : ℤ) ^ 2 - 645180496 * (M : ℤ) ^ 3 - 180916676 * (M : ℤ) ^ 4 - 31610440 * (M : ℤ) ^ 5 - 3366032 * (M : ℤ) ^ 6 - 200008 * (M : ℤ) ^ 7 - 5084 * (M : ℤ) ^ 8) * i0 + (87529680 + 180780516 * (M : ℤ) + 161484216 * (M : ℤ) ^ 2 + 81845035 * (M : ℤ) ^ 3 + 25773995 * (M : ℤ) ^ 4 + 5157442 * (M : ℤ) ^ 5 + 638702 * (M : ℤ) ^ 6 + 44623 * (M : ℤ) ^ 7 + 1343 * (M : ℤ) ^ 8) * i1 + (589105440 + 1229642568 * (M : ℤ) + 1094949336 * (M : ℤ) ^ 2 + 544378838 * (M : ℤ) ^ 3 + 165538076 * (M : ℤ) ^ 4 + 31567112 * (M : ℤ) ^ 5 + 3690404 * (M : ℤ) ^ 6 + 242042 * (M : ℤ) ^ 7 + 6824 * (M : ℤ) ^ 8) * i2 + (-106602048 - 196427952 * (M : ℤ) - 150147120 * (M : ℤ) ^ 2 - 61879172 * (M : ℤ) ^ 3 - 14879688 * (M : ℤ) ^ 4 - 2091344 * (M : ℤ) ^ 5 - 159336 * (M : ℤ) ^ 6 - 5084 * (M : ℤ) ^ 7) * i3 + (-417327120 - 845023284 * (M : ℤ) - 728451192 * (M : ℤ) ^ 2 - 350164759 * (M : ℤ) ^ 3 - 102884047 * (M : ℤ) ^ 4 - 18953326 * (M : ℤ) ^ 5 - 2140978 * (M : ℤ) ^ 6 - 135751 * (M : ℤ) ^ 7 - 3703 * (M : ℤ) ^ 8) * i4 + (43888608 + 77515704 * (M : ℤ) + 56431128 * (M : ℤ) ^ 2 + 22018026 * (M : ℤ) ^ 3 + 4984152 * (M : ℤ) ^ 4 + 655776 * (M : ℤ) ^ 5 + 46512 * (M : ℤ) ^ 6 + 1374 * (M : ℤ) ^ 7) * i5 + (7287840 - 2432952 * (M : ℤ) - 17989464 * (M : ℤ) ^ 2 - 16596842 * (M : ℤ) ^ 3 - 7254104 * (M : ℤ) ^ 4 - 1775168 * (M : ℤ) ^ 5 - 249596 * (M : ℤ) ^ 6 - 18878 * (M : ℤ) ^ 7 - 596 * (M : ℤ) ^ 8) * i6 + (19801440 + 40001928 * (M : ℤ) + 33583308 * (M : ℤ) ^ 2 + 15185616 * (M : ℤ) ^ 3 + 3995064 * (M : ℤ) ^ 4 + 611868 * (M : ℤ) ^ 5 + 50556 * (M : ℤ) ^ 6 + 1740 * (M : ℤ) ^ 7) * i7 + (220978800 + 459289260 * (M : ℤ) + 406620600 * (M : ℤ) ^ 2 + 200652305 * (M : ℤ) ^ 3 + 60453085 * (M : ℤ) ^ 4 + 11402090 * (M : ℤ) ^ 5 + 1316350 * (M : ℤ) ^ 6 + 85145 * (M : ℤ) ^ 7 + 2365 * (M : ℤ) ^ 8) * i8 + (-38279520 - 72482904 * (M : ℤ) - 57108360 * (M : ℤ) ^ 2 - 24316242 * (M : ℤ) ^ 3 - 6051060 * (M : ℤ) ^ 4 - 880956 * (M : ℤ) ^ 5 - 69540 * (M : ℤ) ^ 6 - 2298 * (M : ℤ) ^ 7) * i9 + (-188410320 - 382449204 * (M : ℤ) - 330383148 * (M : ℤ) ^ 2 - 159049559 * (M : ℤ) ^ 3 - 46762978 * (M : ℤ) ^ 4 - 8612636 * (M : ℤ) ^ 5 - 971722 * (M : ℤ) ^ 6 - 61481 * (M : ℤ) ^ 7 - 1672 * (M : ℤ) ^ 8) * i10 + (21954240 + 40735728 * (M : ℤ) + 31417056 * (M : ℤ) ^ 2 + 13091716 * (M : ℤ) ^ 3 + 3189780 * (M : ℤ) ^ 4 + 455092 * (M : ℤ) ^ 5 + 35244 * (M : ℤ) ^ 6 + 1144 * (M : ℤ) ^ 7) * i11 + (47461680 + 92846556 * (M : ℤ) + 77254824 * (M : ℤ) ^ 2 + 35882741 * (M : ℤ) ^ 3 + 10216109 * (M : ℤ) ^ 4 + 1831514 * (M : ℤ) ^ 5 + 202406 * (M : ℤ) ^ 6 + 12629 * (M : ℤ) ^ 7 + 341 * (M : ℤ) ^ 8) * i12 + (-1023120 - 1292004 * (M : ℤ) - 498236 * (M : ℤ) ^ 2 + 3973 * (M : ℤ) ^ 3 + 51670 * (M : ℤ) ^ 4 + 14284 * (M : ℤ) ^ 5 + 1606 * (M : ℤ) ^ 6 + 67 * (M : ℤ) ^ 7) * i13 + (46418400 + 95519160 * (M : ℤ) + 83218296 * (M : ℤ) ^ 2 + 40112170 * (M : ℤ) ^ 3 + 11704336 * (M : ℤ) ^ 4 + 2117920 * (M : ℤ) ^ 5 + 232204 * (M : ℤ) ^ 6 + 14110 * (M : ℤ) ^ 7 + 364 * (M : ℤ) ^ 8) * i14 + (-7922880 - 15281136 * (M : ℤ) - 12262272 * (M : ℤ) ^ 2 - 5312292 * (M : ℤ) ^ 3 - 1342860 * (M : ℤ) ^ 4 - 198204 * (M : ℤ) ^ 5 - 15828 * (M : ℤ) ^ 6 - 528 * (M : ℤ) ^ 7) * i15 + (-50168160 - 101260152 * (M : ℤ) - 86555664 * (M : ℤ) ^ 2 - 40971642 * (M : ℤ) ^ 3 - 11755354 * (M : ℤ) ^ 4 - 2094468 * (M : ℤ) ^ 5 - 226396 * (M : ℤ) ^ 6 - 13578 * (M : ℤ) ^ 7 - 346 * (M : ℤ) ^ 8) * i16 + (6562080 + 12508776 * (M : ℤ) + 9920832 * (M : ℤ) ^ 2 + 4250262 * (M : ℤ) ^ 3 + 1063410 * (M : ℤ) ^ 4 + 155514 * (M : ℤ) ^ 5 + 12318 * (M : ℤ) ^ 6 + 408 * (M : ℤ) ^ 7) * i17 + (28561680 + 56990916 * (M : ℤ) + 48062796 * (M : ℤ) ^ 2 + 22394371 * (M : ℤ) ^ 3 + 6306686 * (M : ℤ) ^ 4 + 1098964 * (M : ℤ) ^ 5 + 115634 * (M : ℤ) ^ 6 + 6709 * (M : ℤ) ^ 7 + 164 * (M : ℤ) ^ 8) * i18 + (-2671200 - 5081400 * (M : ℤ) - 4021712 * (M : ℤ) ^ 2 - 1719506 * (M : ℤ) ^ 3 - 429410 * (M : ℤ) ^ 4 - 62690 * (M : ℤ) ^ 5 - 4958 * (M : ℤ) ^ 6 - 164 * (M : ℤ) ^ 7) * i19 + (498960 + 951012 * (M : ℤ) + 754164 * (M : ℤ) ^ 2 + 323059 * (M : ℤ) ^ 3 + 80820 * (M : ℤ) ^ 4 + 11818 * (M : ℤ) ^ 5 + 936 * (M : ℤ) ^ 6 + 31 * (M : ℤ) ^ 7) * i20 + (127396080 + 274384236 * (M : ℤ) + 248741704 * (M : ℤ) ^ 2 + 124122305 * (M : ℤ) ^ 3 + 37384193 * (M : ℤ) ^ 4 + 6979802 * (M : ℤ) ^ 5 + 791174 * (M : ℤ) ^ 6 + 49913 * (M : ℤ) ^ 7 + 1345 * (M : ℤ) ^ 8) * i21 + (-197144640 - 395639328 * (M : ℤ) - 339200500 * (M : ℤ) ^ 2 - 162894824 * (M : ℤ) ^ 3 - 48050363 * (M : ℤ) ^ 4 - 8930522 * (M : ℤ) ^ 5 - 1022420 * (M : ℤ) ^ 6 - 65966 * (M : ℤ) ^ 7 - 1837 * (M : ℤ) ^ 8) * i22 + (106602048 + 196427952 * (M : ℤ) + 150147120 * (M : ℤ) ^ 2 + 61879172 * (M : ℤ) ^ 3 + 14879688 * (M : ℤ) ^ 4 + 2091344 * (M : ℤ) ^ 5 + 159336 * (M : ℤ) ^ 6 + 5084 * (M : ℤ) ^ 7) * i23 + (13789440 + 11914848 * (M : ℤ) - 5178168 * (M : ℤ) ^ 2 - 10615352 * (M : ℤ) ^ 3 - 5687578 * (M : ℤ) ^ 4 - 1549988 * (M : ℤ) ^ 5 - 234592 * (M : ℤ) ^ 6 - 18788 * (M : ℤ) ^ 7 - 622 * (M : ℤ) ^ 8) * i24 + (81839520 + 157215144 * (M : ℤ) + 125315128 * (M : ℤ) ^ 2 + 53786446 * (M : ℤ) ^ 3 + 13443052 * (M : ℤ) ^ 4 + 1959388 * (M : ℤ) ^ 5 + 154444 * (M : ℤ) ^ 6 + 5086 * (M : ℤ) ^ 7) * i25 + (207627840 + 439177248 * (M : ℤ) + 396571476 * (M : ℤ) ^ 2 + 200011608 * (M : ℤ) ^ 3 + 61706611 * (M : ℤ) ^ 4 + 11937582 * (M : ℤ) ^ 5 + 1415464 * (M : ℤ) ^ 6 + 94122 * (M : ℤ) ^ 7 + 2689 * (M : ℤ) ^ 8) * i26 + (-189060480 - 388166976 * (M : ℤ) - 339820056 * (M : ℤ) ^ 2 - 166109296 * (M : ℤ) ^ 3 - 49685066 * (M : ℤ) ^ 4 - 9326404 * (M : ℤ) ^ 5 - 1074224 * (M : ℤ) ^ 6 - 69484 * (M : ℤ) ^ 7 - 1934 * (M : ℤ) ^ 8) * i27 + (39856320 + 74407104 * (M : ℤ) + 58247988 * (M : ℤ) ^ 2 + 25005904 * (M : ℤ) ^ 3 + 6436003 * (M : ℤ) ^ 4 + 1014286 * (M : ℤ) ^ 5 + 95032 * (M : ℤ) ^ 6 + 4786 * (M : ℤ) ^ 7 + 97 * (M : ℤ) ^ 8) * i28 + (80030160 + 169686612 * (M : ℤ) + 153492276 * (M : ℤ) ^ 2 + 77485487 * (M : ℤ) ^ 3 + 23906216 * (M : ℤ) ^ 4 + 4620968 * (M : ℤ) ^ 5 + 547034 * (M : ℤ) ^ 6 + 36293 * (M : ℤ) ^ 7 + 1034 * (M : ℤ) ^ 8) * i29 + (-94530240 - 194083488 * (M : ℤ) - 169910028 * (M : ℤ) ^ 2 - 83054648 * (M : ℤ) ^ 3 - 24842533 * (M : ℤ) ^ 4 - 4663202 * (M : ℤ) ^ 5 - 537112 * (M : ℤ) ^ 6 - 34742 * (M : ℤ) ^ 7 - 967 * (M : ℤ) ^ 8) * i30 + (43711920 + 87105564 * (M : ℤ) + 73917456 * (M : ℤ) ^ 2 + 35023269 * (M : ℤ) ^ 3 + 10165091 * (M : ℤ) ^ 4 + 1854966 * (M : ℤ) ^ 5 + 208214 * (M : ℤ) ^ 6 + 13161 * (M : ℤ) ^ 7 + 359 * (M : ℤ) ^ 8) * i31 + (-3749760 - 5740992 * (M : ℤ) - 3337368 * (M : ℤ) ^ 2 - 859472 * (M : ℤ) ^ 3 - 51018 * (M : ℤ) ^ 4 + 23452 * (M : ℤ) ^ 5 + 5808 * (M : ℤ) ^ 6 + 532 * (M : ℤ) ^ 7 + 18 * (M : ℤ) ^ 8) * i32 + (-21606480 - 44269236 * (M : ℤ) - 38492868 * (M : ℤ) ^ 2 - 18577271 * (M : ℤ) ^ 3 - 5448668 * (M : ℤ) ^ 4 - 995504 * (M : ℤ) ^ 5 - 110762 * (M : ℤ) ^ 6 - 6869 * (M : ℤ) ^ 7 - 182 * (M : ℤ) ^ 8) * i33 + (123742080 + 228865536 * (M : ℤ) + 180677064 * (M : ℤ) ^ 2 + 79818328 * (M : ℤ) ^ 3 + 21640490 * (M : ℤ) ^ 4 + 3694624 * (M : ℤ) ^ 5 + 388496 * (M : ℤ) ^ 6 + 23032 * (M : ℤ) ^ 7 + 590 * (M : ℤ) ^ 8) * i34 + (23330160 + 40709772 * (M : ℤ) + 30205488 * (M : ℤ) ^ 2 + 12437453 * (M : ℤ) ^ 3 + 3105061 * (M : ℤ) ^ 4 + 480398 * (M : ℤ) ^ 5 + 44842 * (M : ℤ) ^ 6 + 2297 * (M : ℤ) ^ 7 + 49 * (M : ℤ) ^ 8) * i35 + (-18199440 - 36597828 * (M : ℤ) - 30306268 * (M : ℤ) ^ 2 - 13402291 * (M : ℤ) ^ 3 - 3425986 * (M : ℤ) ^ 4 - 507688 * (M : ℤ) ^ 5 - 40498 * (M : ℤ) ^ 6 - 1345 * (M : ℤ) ^ 7) * i36 + (-58423680 - 125417376 * (M : ℤ) - 114999408 * (M : ℤ) ^ 2 - 58908216 * (M : ℤ) ^ 3 - 18457548 * (M : ℤ) ^ 4 - 3625464 * (M : ℤ) ^ 5 - 436272 * (M : ℤ) ^ 6 - 29424 * (M : ℤ) ^ 7 - 852 * (M : ℤ) ^ 8) * i37 + (41348160 + 69760992 * (M : ℤ) + 48715612 * (M : ℤ) ^ 2 + 18347018 * (M : ℤ) ^ 3 + 4039600 * (M : ℤ) ^ 4 + 521468 * (M : ℤ) ^ 5 + 36628 * (M : ℤ) ^ 6 + 1082 * (M : ℤ) ^ 7) * i38 + (10750320 + 18655884 * (M : ℤ) + 13080384 * (M : ℤ) ^ 2 + 4709689 * (M : ℤ) ^ 3 + 885299 * (M : ℤ) ^ 4 + 65686 * (M : ℤ) ^ 5 - 4114 * (M : ℤ) ^ 6 - 1019 * (M : ℤ) ^ 7 - 49 * (M : ℤ) ^ 8) * i39 + (58423680 + 125417376 * (M : ℤ) + 114999408 * (M : ℤ) ^ 2 + 58908216 * (M : ℤ) ^ 3 + 18457548 * (M : ℤ) ^ 4 + 3625464 * (M : ℤ) ^ 5 + 436272 * (M : ℤ) ^ 6 + 29424 * (M : ℤ) ^ 7 + 852 * (M : ℤ) ^ 8) * i40 + (-69174000 - 144073260 * (M : ℤ) - 128079792 * (M : ℤ) ^ 2 - 63617905 * (M : ℤ) ^ 3 - 19342847 * (M : ℤ) ^ 4 - 3691150 * (M : ℤ) ^ 5 - 432158 * (M : ℤ) ^ 6 - 28405 * (M : ℤ) ^ 7 - 803 * (M : ℤ) ^ 8) * i41 + (25356240 + 50010228 * (M : ℤ) + 41830236 * (M : ℤ) ^ 2 + 19436743 * (M : ℤ) ^ 3 + 5499686 * (M : ℤ) ^ 4 + 972052 * (M : ℤ) ^ 5 + 104954 * (M : ℤ) ^ 6 + 6337 * (M : ℤ) ^ 7 + 164 * (M : ℤ) ^ 8) * i42 + (29211840 + 62708688 * (M : ℤ) + 57499704 * (M : ℤ) ^ 2 + 29454108 * (M : ℤ) ^ 3 + 9228774 * (M : ℤ) ^ 4 + 1812732 * (M : ℤ) ^ 5 + 218136 * (M : ℤ) ^ 6 + 14712 * (M : ℤ) ^ 7 + 426 * (M : ℤ) ^ 8) * i43 + (-54568080 - 112718916 * (M : ℤ) - 99329940 * (M : ℤ) ^ 2 - 48890851 * (M : ℤ) ^ 3 - 14728460 * (M : ℤ) ^ 4 - 2784784 * (M : ℤ) ^ 5 - 323090 * (M : ℤ) ^ 6 - 21049 * (M : ℤ) ^ 7 - 590 * (M : ℤ) ^ 8) * i44 + (39962160 + 81364572 * (M : ℤ) + 70580088 * (M : ℤ) ^ 2 + 34163797 * (M : ℤ) ^ 3 + 10114073 * (M : ℤ) ^ 4 + 1878418 * (M : ℤ) ^ 5 + 214022 * (M : ℤ) ^ 6 + 13693 * (M : ℤ) ^ 7 + 377 * (M : ℤ) ^ 8) * i45 + (-25356240 - 50010228 * (M : ℤ) - 41830236 * (M : ℤ) ^ 2 - 19436743 * (M : ℤ) ^ 3 - 5499686 * (M : ℤ) ^ 4 - 972052 * (M : ℤ) ^ 5 - 104954 * (M : ℤ) ^ 6 - 6337 * (M : ℤ) ^ 7 - 164 * (M : ℤ) ^ 8) * i46 + (-36514800 - 67431420 * (M : ℤ) - 53836092 * (M : ℤ) ^ 2 - 24274515 * (M : ℤ) ^ 3 - 6762237 * (M : ℤ) ^ 4 - 1191990 * (M : ℤ) ^ 5 - 129858 * (M : ℤ) ^ 6 - 7995 * (M : ℤ) ^ 7 - 213 * (M : ℤ) ^ 8) * i47 + (14605920 + 31354344 * (M : ℤ) + 28749852 * (M : ℤ) ^ 2 + 14727054 * (M : ℤ) ^ 3 + 4614387 * (M : ℤ) ^ 4 + 906366 * (M : ℤ) ^ 5 + 109068 * (M : ℤ) ^ 6 + 7356 * (M : ℤ) ^ 7 + 213 * (M : ℤ) ^ 8) * i48 + (-20623680 - 34706976 * (M : ℤ) - 24328348 * (M : ℤ) ^ 2 - 9248330 * (M : ℤ) ^ 3 - 2065360 * (M : ℤ) ^ 4 - 271544 * (M : ℤ) ^ 5 - 19492 * (M : ℤ) ^ 6 - 590 * (M : ℤ) ^ 7) * i49 + (-24343200 - 41708520 * (M : ℤ) - 30005016 * (M : ℤ) ^ 2 - 11756058 * (M : ℤ) ^ 3 - 2711130 * (M : ℤ) ^ 4 - 368250 * (M : ℤ) ^ 5 - 27294 * (M : ℤ) ^ 6 - 852 * (M : ℤ) ^ 7) * i50 + (-14605920 - 31354344 * (M : ℤ) - 28749852 * (M : ℤ) ^ 2 - 14727054 * (M : ℤ) ^ 3 - 4614387 * (M : ℤ) ^ 4 - 906366 * (M : ℤ) ^ 5 - 109068 * (M : ℤ) ^ 6 - 7356 * (M : ℤ) ^ 7 - 213 * (M : ℤ) ^ 8) * i51 + (14605920 + 31354344 * (M : ℤ) + 28749852 * (M : ℤ) ^ 2 + 14727054 * (M : ℤ) ^ 3 + 4614387 * (M : ℤ) ^ 4 + 906366 * (M : ℤ) ^ 5 + 109068 * (M : ℤ) ^ 6 + 7356 * (M : ℤ) ^ 7 + 213 * (M : ℤ) ^ 8) * i52 + (-14605920 - 31354344 * (M : ℤ) - 28749852 * (M : ℤ) ^ 2 - 14727054 * (M : ℤ) ^ 3 - 4614387 * (M : ℤ) ^ 4 - 906366 * (M : ℤ) ^ 5 - 109068 * (M : ℤ) ^ 6 - 7356 * (M : ℤ) ^ 7 - 213 * (M : ℤ) ^ 8) * i53 + (14605920 + 31354344 * (M : ℤ) + 28749852 * (M : ℤ) ^ 2 + 14727054 * (M : ℤ) ^ 3 + 4614387 * (M : ℤ) ^ 4 + 906366 * (M : ℤ) ^ 5 + 109068 * (M : ℤ) ^ 6 + 7356 * (M : ℤ) ^ 7 + 213 * (M : ℤ) ^ 8) * i54 + (-14605920 - 31354344 * (M : ℤ) - 28749852 * (M : ℤ) ^ 2 - 14727054 * (M : ℤ) ^ 3 - 4614387 * (M : ℤ) ^ 4 - 906366 * (M : ℤ) ^ 5 - 109068 * (M : ℤ) ^ 6 - 7356 * (M : ℤ) ^ 7 - 213 * (M : ℤ) ^ 8) * i55 + (14605920 + 31354344 * (M : ℤ) + 28749852 * (M : ℤ) ^ 2 + 14727054 * (M : ℤ) ^ 3 + 4614387 * (M : ℤ) ^ 4 + 906366 * (M : ℤ) ^ 5 + 109068 * (M : ℤ) ^ 6 + 7356 * (M : ℤ) ^ 7 + 213 * (M : ℤ) ^ 8) * i56 + (7302960 + 12025692 * (M : ℤ) + 8362080 * (M : ℤ) ^ 2 + 3182487 * (M : ℤ) ^ 3 + 715950 * (M : ℤ) ^ 4 + 95208 * (M : ℤ) ^ 5 + 6930 * (M : ℤ) ^ 6 + 213 * (M : ℤ) ^ 7) * i57

end OMA.P

theorem OMA.solution : type_of% @OMA.S_oeis_a026152.main :=
  OMA.P.part0
