import OMAStatements.S_oeis_a026154
import Mathlib

open OMA.S_oeis_a026154 Polynomial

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

lemma a_eq' (m : ℕ) (j0 j1 j2 j3 : ℤ) (hm : 1 ≤ m) (hs : 3 ≤ m + 1) (h0 : j0 = (m : ℤ) + 1 - 3)
    (h1 : j1 = (m : ℤ) - 1 - 3) (h2 : j2 = (m : ℤ) + 7 + 3) (h3 : j3 = (m : ℤ) + 5 + 3) :
    ((a (m + 1) : ℕ) : ℤ) = cz m j0 + cz m j1 - cz m j2 - cz m j3 := by
  subst h0 h1 h2 h3
  obtain ⟨L, rfl⟩ : ∃ L, m = L + 1 := ⟨m - 1, by omega⟩
  have h := T_eq L (L + 2 - 3) (by omega)
  have e : a (L + 1 + 1) = T (L + 2) (L + 2 - 3) := rfl
  rw [e, h]
  unfold Rf
  rw [Nat.cast_sub (by omega : 3 ≤ L + 2)]
  push_cast
  ring_nf

set_option maxHeartbeats 25600000 in
set_option maxRecDepth 8000 in
lemma part0 : ∀ n : ℕ, 9 ≤ n →
      ((n : ℤ) + 9) * (a n : ℤ) + (-7 * (n : ℤ) - 47) * (a (n - 1) : ℤ) + (13 * (n : ℤ) + 51) * (a (n - 2) : ℤ) + (5 * (n : ℤ) + 37) * (a (n - 3) : ℤ) + 2 * (-13 * (n : ℤ) - 6) * (a (n - 4) : ℤ) + 2 * ((n : ℤ) - 13) * (a (n - 5) : ℤ) + 12 * ((n : ℤ) - 4) * (a (n - 6) : ℤ) = 0 := by
  intro n hn
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 9 := ⟨n - 9, by omega⟩
  have t1 : M + 9 - 1 = M + 8 := by omega
  have t2 : M + 9 - 2 = M + 7 := by omega
  have t3 : M + 9 - 3 = M + 6 := by omega
  have t4 : M + 9 - 4 = M + 5 := by omega
  have t5 : M + 9 - 5 = M + 4 := by omega
  have t6 : M + 9 - 6 = M + 3 := by omega
  simp only [t1, t2, t3, t4, t5, t6]
  have a0 : ((a (M + 9) : ℕ) : ℤ) = cz (M + 8) ((M : ℤ) + 6) + cz (M + 8) ((M : ℤ) + 4) - cz (M + 8) ((M : ℤ) + 18) - cz (M + 8) ((M : ℤ) + 16) :=
    a_eq' (M + 8) _ _ _ _ (by omega) (by omega) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  have a1 : ((a (M + 8) : ℕ) : ℤ) = cz (M + 7) ((M : ℤ) + 5) + cz (M + 7) ((M : ℤ) + 3) - cz (M + 7) ((M : ℤ) + 17) - cz (M + 7) ((M : ℤ) + 15) :=
    a_eq' (M + 7) _ _ _ _ (by omega) (by omega) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  have a2 : ((a (M + 7) : ℕ) : ℤ) = cz (M + 6) ((M : ℤ) + 4) + cz (M + 6) ((M : ℤ) + 2) - cz (M + 6) ((M : ℤ) + 16) - cz (M + 6) ((M : ℤ) + 14) :=
    a_eq' (M + 6) _ _ _ _ (by omega) (by omega) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  have a3 : ((a (M + 6) : ℕ) : ℤ) = cz (M + 5) ((M : ℤ) + 3) + cz (M + 5) ((M : ℤ) + 1) - cz (M + 5) ((M : ℤ) + 15) - cz (M + 5) ((M : ℤ) + 13) :=
    a_eq' (M + 5) _ _ _ _ (by omega) (by omega) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  have a4 : ((a (M + 5) : ℕ) : ℤ) = cz (M + 4) ((M : ℤ) + 2) + cz (M + 4) (M : ℤ) - cz (M + 4) ((M : ℤ) + 14) - cz (M + 4) ((M : ℤ) + 12) :=
    a_eq' (M + 4) _ _ _ _ (by omega) (by omega) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  have a5 : ((a (M + 4) : ℕ) : ℤ) = cz (M + 3) ((M : ℤ) + 1) + cz (M + 3) ((M : ℤ) - 1) - cz (M + 3) ((M : ℤ) + 13) - cz (M + 3) ((M : ℤ) + 11) :=
    a_eq' (M + 3) _ _ _ _ (by omega) (by omega) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  have a6 : ((a (M + 3) : ℕ) : ℤ) = cz (M + 2) (M : ℤ) + cz (M + 2) ((M : ℤ) - 2) - cz (M + 2) ((M : ℤ) + 12) - cz (M + 2) ((M : ℤ) + 10) :=
    a_eq' (M + 2) _ _ _ _ (by omega) (by omega) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  rw [a0, a1, a2, a3, a4, a5, a6]
  have i0 := zB' (M + 7) (M + 8) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (by omega) (by ring) (by ring)
  have i1 := zB' (M + 7) (M + 8) ((M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) (by omega) (by ring) (by ring)
  have i2 := zB' (M + 7) (M + 8) ((M : ℤ) + 5) ((M : ℤ) + 4) ((M : ℤ) + 3) (by omega) (by ring) (by ring)
  have i3 := zA' (M + 8) ((M : ℤ) + 8) ((M : ℤ) + 5) ((M : ℤ) + 4) ((M : ℤ) + 3) (by push_cast; ring) (by ring) (by ring)
  have i4 := zB' (M + 7) (M + 8) ((M : ℤ) + 6) ((M : ℤ) + 5) ((M : ℤ) + 4) (by omega) (by ring) (by ring)
  have i5 := zA' (M + 8) ((M : ℤ) + 8) ((M : ℤ) + 6) ((M : ℤ) + 5) ((M : ℤ) + 4) (by push_cast; ring) (by ring) (by ring)
  have i6 := zB' (M + 7) (M + 8) ((M : ℤ) + 7) ((M : ℤ) + 6) ((M : ℤ) + 5) (by omega) (by ring) (by ring)
  have i7 := zA' (M + 8) ((M : ℤ) + 8) ((M : ℤ) + 7) ((M : ℤ) + 6) ((M : ℤ) + 5) (by push_cast; ring) (by ring) (by ring)
  have i8 := zB' (M + 7) (M + 8) ((M : ℤ) + 8) ((M : ℤ) + 7) ((M : ℤ) + 6) (by omega) (by ring) (by ring)
  have i9 := zA' (M + 8) ((M : ℤ) + 8) ((M : ℤ) + 8) ((M : ℤ) + 7) ((M : ℤ) + 6) (by push_cast; ring) (by ring) (by ring)
  have i10 := zB' (M + 7) (M + 8) ((M : ℤ) + 9) ((M : ℤ) + 8) ((M : ℤ) + 7) (by omega) (by ring) (by ring)
  have i11 := zA' (M + 8) ((M : ℤ) + 8) ((M : ℤ) + 9) ((M : ℤ) + 8) ((M : ℤ) + 7) (by push_cast; ring) (by ring) (by ring)
  have i12 := zB' (M + 7) (M + 8) ((M : ℤ) + 10) ((M : ℤ) + 9) ((M : ℤ) + 8) (by omega) (by ring) (by ring)
  have i13 := zA' (M + 8) ((M : ℤ) + 8) ((M : ℤ) + 10) ((M : ℤ) + 9) ((M : ℤ) + 8) (by push_cast; ring) (by ring) (by ring)
  have i14 := zB' (M + 7) (M + 8) ((M : ℤ) + 11) ((M : ℤ) + 10) ((M : ℤ) + 9) (by omega) (by ring) (by ring)
  have i15 := zA' (M + 8) ((M : ℤ) + 8) ((M : ℤ) + 11) ((M : ℤ) + 10) ((M : ℤ) + 9) (by push_cast; ring) (by ring) (by ring)
  have i16 := zB' (M + 7) (M + 8) ((M : ℤ) + 12) ((M : ℤ) + 11) ((M : ℤ) + 10) (by omega) (by ring) (by ring)
  have i17 := zA' (M + 8) ((M : ℤ) + 8) ((M : ℤ) + 12) ((M : ℤ) + 11) ((M : ℤ) + 10) (by push_cast; ring) (by ring) (by ring)
  have i18 := zB' (M + 7) (M + 8) ((M : ℤ) + 13) ((M : ℤ) + 12) ((M : ℤ) + 11) (by omega) (by ring) (by ring)
  have i19 := zA' (M + 8) ((M : ℤ) + 8) ((M : ℤ) + 13) ((M : ℤ) + 12) ((M : ℤ) + 11) (by push_cast; ring) (by ring) (by ring)
  have i20 := zB' (M + 7) (M + 8) ((M : ℤ) + 14) ((M : ℤ) + 13) ((M : ℤ) + 12) (by omega) (by ring) (by ring)
  have i21 := zA' (M + 8) ((M : ℤ) + 8) ((M : ℤ) + 14) ((M : ℤ) + 13) ((M : ℤ) + 12) (by push_cast; ring) (by ring) (by ring)
  have i22 := zB' (M + 7) (M + 8) ((M : ℤ) + 15) ((M : ℤ) + 14) ((M : ℤ) + 13) (by omega) (by ring) (by ring)
  have i23 := zA' (M + 8) ((M : ℤ) + 8) ((M : ℤ) + 15) ((M : ℤ) + 14) ((M : ℤ) + 13) (by push_cast; ring) (by ring) (by ring)
  have i24 := zB' (M + 7) (M + 8) ((M : ℤ) + 16) ((M : ℤ) + 15) ((M : ℤ) + 14) (by omega) (by ring) (by ring)
  have i25 := zA' (M + 8) ((M : ℤ) + 8) ((M : ℤ) + 16) ((M : ℤ) + 15) ((M : ℤ) + 14) (by push_cast; ring) (by ring) (by ring)
  have i26 := zB' (M + 7) (M + 8) ((M : ℤ) + 17) ((M : ℤ) + 16) ((M : ℤ) + 15) (by omega) (by ring) (by ring)
  have i27 := zA' (M + 8) ((M : ℤ) + 8) ((M : ℤ) + 17) ((M : ℤ) + 16) ((M : ℤ) + 15) (by push_cast; ring) (by ring) (by ring)
  have i28 := zA' (M + 8) ((M : ℤ) + 8) ((M : ℤ) + 18) ((M : ℤ) + 17) ((M : ℤ) + 16) (by push_cast; ring) (by ring) (by ring)
  have i29 := zB' (M + 6) (M + 7) ((M : ℤ) + 2) ((M : ℤ) + 1) (M : ℤ) (by omega) (by ring) (by ring)
  have i30 := zB' (M + 6) (M + 7) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (by omega) (by ring) (by ring)
  have i31 := zA' (M + 7) ((M : ℤ) + 7) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (by push_cast; ring) (by ring) (by ring)
  have i32 := zB' (M + 6) (M + 7) ((M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) (by omega) (by ring) (by ring)
  have i33 := zA' (M + 7) ((M : ℤ) + 7) ((M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) (by push_cast; ring) (by ring) (by ring)
  have i34 := zB' (M + 6) (M + 7) ((M : ℤ) + 5) ((M : ℤ) + 4) ((M : ℤ) + 3) (by omega) (by ring) (by ring)
  have i35 := zB' (M + 6) (M + 7) ((M : ℤ) + 6) ((M : ℤ) + 5) ((M : ℤ) + 4) (by omega) (by ring) (by ring)
  have i36 := zB' (M + 6) (M + 7) ((M : ℤ) + 7) ((M : ℤ) + 6) ((M : ℤ) + 5) (by omega) (by ring) (by ring)
  have i37 := zB' (M + 6) (M + 7) ((M : ℤ) + 8) ((M : ℤ) + 7) ((M : ℤ) + 6) (by omega) (by ring) (by ring)
  have i38 := zB' (M + 6) (M + 7) ((M : ℤ) + 9) ((M : ℤ) + 8) ((M : ℤ) + 7) (by omega) (by ring) (by ring)
  have i39 := zB' (M + 6) (M + 7) ((M : ℤ) + 10) ((M : ℤ) + 9) ((M : ℤ) + 8) (by omega) (by ring) (by ring)
  have i40 := zB' (M + 6) (M + 7) ((M : ℤ) + 11) ((M : ℤ) + 10) ((M : ℤ) + 9) (by omega) (by ring) (by ring)
  have i41 := zB' (M + 6) (M + 7) ((M : ℤ) + 12) ((M : ℤ) + 11) ((M : ℤ) + 10) (by omega) (by ring) (by ring)
  have i42 := zB' (M + 6) (M + 7) ((M : ℤ) + 13) ((M : ℤ) + 12) ((M : ℤ) + 11) (by omega) (by ring) (by ring)
  have i43 := zB' (M + 6) (M + 7) ((M : ℤ) + 14) ((M : ℤ) + 13) ((M : ℤ) + 12) (by omega) (by ring) (by ring)
  have i44 := zB' (M + 6) (M + 7) ((M : ℤ) + 15) ((M : ℤ) + 14) ((M : ℤ) + 13) (by omega) (by ring) (by ring)
  have i45 := zB' (M + 6) (M + 7) ((M : ℤ) + 16) ((M : ℤ) + 15) ((M : ℤ) + 14) (by omega) (by ring) (by ring)
  have i46 := zB' (M + 5) (M + 6) ((M : ℤ) + 1) (M : ℤ) ((M : ℤ) - 1) (by omega) (by ring) (by ring)
  have i47 := zB' (M + 5) (M + 6) ((M : ℤ) + 2) ((M : ℤ) + 1) (M : ℤ) (by omega) (by ring) (by ring)
  have i48 := zA' (M + 6) ((M : ℤ) + 6) ((M : ℤ) + 2) ((M : ℤ) + 1) (M : ℤ) (by push_cast; ring) (by ring) (by ring)
  have i49 := zB' (M + 5) (M + 6) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (by omega) (by ring) (by ring)
  have i50 := zA' (M + 6) ((M : ℤ) + 6) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (by push_cast; ring) (by ring) (by ring)
  have i51 := zB' (M + 5) (M + 6) ((M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) (by omega) (by ring) (by ring)
  have i52 := zB' (M + 5) (M + 6) ((M : ℤ) + 5) ((M : ℤ) + 4) ((M : ℤ) + 3) (by omega) (by ring) (by ring)
  have i53 := zB' (M + 5) (M + 6) ((M : ℤ) + 6) ((M : ℤ) + 5) ((M : ℤ) + 4) (by omega) (by ring) (by ring)
  have i54 := zB' (M + 5) (M + 6) ((M : ℤ) + 7) ((M : ℤ) + 6) ((M : ℤ) + 5) (by omega) (by ring) (by ring)
  have i55 := zB' (M + 5) (M + 6) ((M : ℤ) + 8) ((M : ℤ) + 7) ((M : ℤ) + 6) (by omega) (by ring) (by ring)
  have i56 := zB' (M + 5) (M + 6) ((M : ℤ) + 9) ((M : ℤ) + 8) ((M : ℤ) + 7) (by omega) (by ring) (by ring)
  have i57 := zB' (M + 5) (M + 6) ((M : ℤ) + 10) ((M : ℤ) + 9) ((M : ℤ) + 8) (by omega) (by ring) (by ring)
  have i58 := zB' (M + 5) (M + 6) ((M : ℤ) + 11) ((M : ℤ) + 10) ((M : ℤ) + 9) (by omega) (by ring) (by ring)
  have i59 := zB' (M + 5) (M + 6) ((M : ℤ) + 12) ((M : ℤ) + 11) ((M : ℤ) + 10) (by omega) (by ring) (by ring)
  have i60 := zB' (M + 5) (M + 6) ((M : ℤ) + 13) ((M : ℤ) + 12) ((M : ℤ) + 11) (by omega) (by ring) (by ring)
  have i61 := zB' (M + 5) (M + 6) ((M : ℤ) + 14) ((M : ℤ) + 13) ((M : ℤ) + 12) (by omega) (by ring) (by ring)
  have i62 := zB' (M + 5) (M + 6) ((M : ℤ) + 15) ((M : ℤ) + 14) ((M : ℤ) + 13) (by omega) (by ring) (by ring)
  have i63 := zB' (M + 4) (M + 5) (M : ℤ) ((M : ℤ) - 1) ((M : ℤ) - 2) (by omega) (by ring) (by ring)
  have i64 := zB' (M + 4) (M + 5) ((M : ℤ) + 1) (M : ℤ) ((M : ℤ) - 1) (by omega) (by ring) (by ring)
  have i65 := zA' (M + 5) ((M : ℤ) + 5) ((M : ℤ) + 1) (M : ℤ) ((M : ℤ) - 1) (by push_cast; ring) (by ring) (by ring)
  have i66 := zB' (M + 4) (M + 5) ((M : ℤ) + 2) ((M : ℤ) + 1) (M : ℤ) (by omega) (by ring) (by ring)
  have i67 := zA' (M + 5) ((M : ℤ) + 5) ((M : ℤ) + 2) ((M : ℤ) + 1) (M : ℤ) (by push_cast; ring) (by ring) (by ring)
  have i68 := zB' (M + 4) (M + 5) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (by omega) (by ring) (by ring)
  have i69 := zB' (M + 4) (M + 5) ((M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) (by omega) (by ring) (by ring)
  have i70 := zB' (M + 4) (M + 5) ((M : ℤ) + 5) ((M : ℤ) + 4) ((M : ℤ) + 3) (by omega) (by ring) (by ring)
  have i71 := zB' (M + 4) (M + 5) ((M : ℤ) + 6) ((M : ℤ) + 5) ((M : ℤ) + 4) (by omega) (by ring) (by ring)
  have i72 := zB' (M + 4) (M + 5) ((M : ℤ) + 7) ((M : ℤ) + 6) ((M : ℤ) + 5) (by omega) (by ring) (by ring)
  have i73 := zB' (M + 4) (M + 5) ((M : ℤ) + 8) ((M : ℤ) + 7) ((M : ℤ) + 6) (by omega) (by ring) (by ring)
  have i74 := zB' (M + 4) (M + 5) ((M : ℤ) + 9) ((M : ℤ) + 8) ((M : ℤ) + 7) (by omega) (by ring) (by ring)
  have i75 := zB' (M + 4) (M + 5) ((M : ℤ) + 10) ((M : ℤ) + 9) ((M : ℤ) + 8) (by omega) (by ring) (by ring)
  have i76 := zB' (M + 4) (M + 5) ((M : ℤ) + 11) ((M : ℤ) + 10) ((M : ℤ) + 9) (by omega) (by ring) (by ring)
  have i77 := zB' (M + 4) (M + 5) ((M : ℤ) + 12) ((M : ℤ) + 11) ((M : ℤ) + 10) (by omega) (by ring) (by ring)
  have i78 := zB' (M + 4) (M + 5) ((M : ℤ) + 13) ((M : ℤ) + 12) ((M : ℤ) + 11) (by omega) (by ring) (by ring)
  have i79 := zB' (M + 4) (M + 5) ((M : ℤ) + 14) ((M : ℤ) + 13) ((M : ℤ) + 12) (by omega) (by ring) (by ring)
  have i80 := zB' (M + 3) (M + 4) ((M : ℤ) - 1) ((M : ℤ) - 2) ((M : ℤ) - 3) (by omega) (by ring) (by ring)
  have i81 := zB' (M + 3) (M + 4) (M : ℤ) ((M : ℤ) - 1) ((M : ℤ) - 2) (by omega) (by ring) (by ring)
  have i82 := zA' (M + 4) ((M : ℤ) + 4) (M : ℤ) ((M : ℤ) - 1) ((M : ℤ) - 2) (by push_cast; ring) (by ring) (by ring)
  have i83 := zB' (M + 3) (M + 4) ((M : ℤ) + 1) (M : ℤ) ((M : ℤ) - 1) (by omega) (by ring) (by ring)
  have i84 := zA' (M + 4) ((M : ℤ) + 4) ((M : ℤ) + 1) (M : ℤ) ((M : ℤ) - 1) (by push_cast; ring) (by ring) (by ring)
  have i85 := zB' (M + 3) (M + 4) ((M : ℤ) + 2) ((M : ℤ) + 1) (M : ℤ) (by omega) (by ring) (by ring)
  have i86 := zB' (M + 3) (M + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (by omega) (by ring) (by ring)
  have i87 := zB' (M + 3) (M + 4) ((M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) (by omega) (by ring) (by ring)
  have i88 := zB' (M + 3) (M + 4) ((M : ℤ) + 5) ((M : ℤ) + 4) ((M : ℤ) + 3) (by omega) (by ring) (by ring)
  have i89 := zB' (M + 3) (M + 4) ((M : ℤ) + 6) ((M : ℤ) + 5) ((M : ℤ) + 4) (by omega) (by ring) (by ring)
  have i90 := zB' (M + 3) (M + 4) ((M : ℤ) + 7) ((M : ℤ) + 6) ((M : ℤ) + 5) (by omega) (by ring) (by ring)
  have i91 := zB' (M + 3) (M + 4) ((M : ℤ) + 8) ((M : ℤ) + 7) ((M : ℤ) + 6) (by omega) (by ring) (by ring)
  have i92 := zB' (M + 3) (M + 4) ((M : ℤ) + 9) ((M : ℤ) + 8) ((M : ℤ) + 7) (by omega) (by ring) (by ring)
  have i93 := zB' (M + 3) (M + 4) ((M : ℤ) + 10) ((M : ℤ) + 9) ((M : ℤ) + 8) (by omega) (by ring) (by ring)
  have i94 := zB' (M + 3) (M + 4) ((M : ℤ) + 11) ((M : ℤ) + 10) ((M : ℤ) + 9) (by omega) (by ring) (by ring)
  have i95 := zB' (M + 3) (M + 4) ((M : ℤ) + 12) ((M : ℤ) + 11) ((M : ℤ) + 10) (by omega) (by ring) (by ring)
  have i96 := zB' (M + 3) (M + 4) ((M : ℤ) + 13) ((M : ℤ) + 12) ((M : ℤ) + 11) (by omega) (by ring) (by ring)
  have i97 := zA' (M + 3) ((M : ℤ) + 3) ((M : ℤ) - 1) ((M : ℤ) - 2) ((M : ℤ) - 3) (by push_cast; ring) (by ring) (by ring)
  have i98 := zB' (M + 2) (M + 3) (M : ℤ) ((M : ℤ) - 1) ((M : ℤ) - 2) (by omega) (by ring) (by ring)
  have i99 := zA' (M + 3) ((M : ℤ) + 3) (M : ℤ) ((M : ℤ) - 1) ((M : ℤ) - 2) (by push_cast; ring) (by ring) (by ring)
  have i100 := zB' (M + 2) (M + 3) ((M : ℤ) + 1) (M : ℤ) ((M : ℤ) - 1) (by omega) (by ring) (by ring)
  have i101 := zB' (M + 2) (M + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (M : ℤ) (by omega) (by ring) (by ring)
  have i102 := zB' (M + 2) (M + 3) ((M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) (by omega) (by ring) (by ring)
  have i103 := zB' (M + 2) (M + 3) ((M : ℤ) + 5) ((M : ℤ) + 4) ((M : ℤ) + 3) (by omega) (by ring) (by ring)
  have i104 := zB' (M + 2) (M + 3) ((M : ℤ) + 7) ((M : ℤ) + 6) ((M : ℤ) + 5) (by omega) (by ring) (by ring)
  have i105 := zB' (M + 2) (M + 3) ((M : ℤ) + 8) ((M : ℤ) + 7) ((M : ℤ) + 6) (by omega) (by ring) (by ring)
  have i106 := zB' (M + 2) (M + 3) ((M : ℤ) + 10) ((M : ℤ) + 9) ((M : ℤ) + 8) (by omega) (by ring) (by ring)
  have i107 := zB' (M + 2) (M + 3) ((M : ℤ) + 11) ((M : ℤ) + 10) ((M : ℤ) + 9) (by omega) (by ring) (by ring)
  have i108 := zB' (M + 2) (M + 3) ((M : ℤ) + 12) ((M : ℤ) + 11) ((M : ℤ) + 10) (by omega) (by ring) (by ring)
  push_cast
  have hden : (79833600 + 101378880 * (M : ℤ) + 56231712 * (M : ℤ) ^ 2 + 17893196 * (M : ℤ) ^ 3 + 3602088 * (M : ℤ) ^ 4 + 476049 * (M : ℤ) ^ 5 + 41328 * (M : ℤ) ^ 6 + 2274 * (M : ℤ) ^ 7 + 72 * (M : ℤ) ^ 8 + (M : ℤ) ^ 9 : ℤ) ≠ 0 := by positivity
  refine (mul_eq_zero.mp (?_ : (79833600 + 101378880 * (M : ℤ) + 56231712 * (M : ℤ) ^ 2 + 17893196 * (M : ℤ) ^ 3 + 3602088 * (M : ℤ) ^ 4 + 476049 * (M : ℤ) ^ 5 + 41328 * (M : ℤ) ^ 6 + 2274 * (M : ℤ) ^ 7 + 72 * (M : ℤ) ^ 8 + (M : ℤ) ^ 9 : ℤ) * _ = 0)).resolve_left hden
  linear_combination (-2813382823680 - 3776667948288 * (M : ℤ) - 2241618957072 * (M : ℤ) ^ 2 - 775285624448 * (M : ℤ) ^ 3 - 173155172900 * (M : ℤ) ^ 4 - 26112752796 * (M : ℤ) ^ 5 - 2694544896 * (M : ℤ) ^ 6 - 187975032 * (M : ℤ) ^ 7 - 8489220 * (M : ℤ) ^ 8 - 224236 * (M : ℤ) ^ 9 - 2632 * (M : ℤ) ^ 10) * i0 + (1287387509760 + 1804542759936 * (M : ℤ) + 1122616829376 * (M : ℤ) ^ 2 + 408431250688 * (M : ℤ) ^ 3 + 96290683424 * (M : ℤ) ^ 4 + 15378501624 * (M : ℤ) ^ 5 + 1685732376 * (M : ℤ) ^ 6 + 125278464 * (M : ℤ) ^ 7 + 6042912 * (M : ℤ) ^ 8 + 170888 * (M : ℤ) ^ 9 + 2152 * (M : ℤ) ^ 10) * i1 + (1296976665600 + 1830858065280 * (M : ℤ) + 1147015953792 * (M : ℤ) ^ 2 + 420194494952 * (M : ℤ) ^ 3 + 99727552036 * (M : ℤ) ^ 4 + 16029500718 * (M : ℤ) ^ 5 + 1767755535 * (M : ℤ) ^ 6 + 132121788 * (M : ℤ) ^ 7 + 6406734 * (M : ℤ) ^ 8 + 182062 * (M : ℤ) ^ 9 + 2303 * (M : ℤ) ^ 10) * i2 + (-216414063360 - 273865683456 * (M : ℤ) - 151365636432 * (M : ℤ) ^ 2 - 47993845232 * (M : ℤ) ^ 3 - 9627794436 * (M : ℤ) ^ 4 - 1268073720 * (M : ℤ) ^ 5 - 109728552 * (M : ℤ) ^ 6 - 6018960 * (M : ℤ) ^ 7 - 190020 * (M : ℤ) ^ 8 - 2632 * (M : ℤ) ^ 9) * i3 + (-1797373670400 - 2520028897920 * (M : ℤ) - 1567704310848 * (M : ℤ) ^ 2 - 570192989656 * (M : ℤ) ^ 3 - 134347560528 * (M : ℤ) ^ 4 - 21437581074 * (M : ℤ) ^ 5 - 2347180416 * (M : ℤ) ^ 6 - 174188964 * (M : ℤ) ^ 7 - 8388432 * (M : ℤ) ^ 8 - 236786 * (M : ℤ) ^ 9 - 2976 * (M : ℤ) ^ 10) * i4 + (179300563200 + 226566689760 * (M : ℤ) + 125033261304 * (M : ℤ) ^ 2 + 39582921756 * (M : ℤ) ^ 3 + 7928017386 * (M : ℤ) ^ 4 + 1042550679 * (M : ℤ) ^ 5 + 90072996 * (M : ℤ) ^ 6 + 4933254 * (M : ℤ) ^ 7 + 155514 * (M : ℤ) ^ 8 + 2151 * (M : ℤ) ^ 9) * i5 + (725527756800 + 1011383562240 * (M : ℤ) + 625389175296 * (M : ℤ) ^ 2 + 226042736384 * (M : ℤ) ^ 3 + 52919300832 * (M : ℤ) ^ 4 + 8389488576 * (M : ℤ) ^ 5 + 912572136 * (M : ℤ) ^ 6 + 67284096 * (M : ℤ) ^ 7 + 3219408 * (M : ℤ) ^ 8 + 90304 * (M : ℤ) ^ 9 + 1128 * (M : ℤ) ^ 10) * i6 + (-29363212800 - 36838297440 * (M : ℤ) - 20176308936 * (M : ℤ) ^ 2 - 6337529452 * (M : ℤ) ^ 3 - 1259253462 * (M : ℤ) ^ 4 - 164278263 * (M : ℤ) ^ 5 - 14081970 * (M : ℤ) ^ 6 - 765396 * (M : ℤ) ^ 7 - 23952 * (M : ℤ) ^ 8 - 329 * (M : ℤ) ^ 9) * i7 + (377133926400 + 526414821120 * (M : ℤ) + 325959041088 * (M : ℤ) ^ 2 + 117985326544 * (M : ℤ) ^ 3 + 27662715332 * (M : ℤ) ^ 4 + 4392097836 * (M : ℤ) ^ 5 + 478482627 * (M : ℤ) ^ 6 + 35332536 * (M : ℤ) ^ 7 + 1693158 * (M : ℤ) ^ 8 + 47564 * (M : ℤ) ^ 9 + 595 * (M : ℤ) ^ 10) * i8 + (-66428087040 - 84312816768 * (M : ℤ) - 46738616832 * (M : ℤ) ^ 2 - 14862683132 * (M : ℤ) ^ 3 - 2989807518 * (M : ℤ) ^ 4 - 394806654 * (M : ℤ) ^ 5 - 34244112 * (M : ℤ) ^ 6 - 1882380 * (M : ℤ) ^ 7 - 59538 * (M : ℤ) ^ 8 - 826 * (M : ℤ) ^ 9) * i9 + (-662459212800 - 918920039040 * (M : ℤ) - 565252396416 * (M : ℤ) ^ 2 - 203191196184 * (M : ℤ) ^ 3 - 47300205932 * (M : ℤ) ^ 4 - 7455086226 * (M : ℤ) ^ 5 - 806135421 * (M : ℤ) ^ 6 - 59081796 * (M : ℤ) ^ 7 - 2810058 * (M : ℤ) ^ 8 - 78354 * (M : ℤ) ^ 9 - 973 * (M : ℤ) ^ 10) * i10 + (65157039360 + 82589782752 * (M : ℤ) + 45718394376 * (M : ℤ) ^ 2 + 14516445560 * (M : ℤ) ^ 3 + 2915595456 * (M : ℤ) ^ 4 + 384388719 * (M : ℤ) ^ 5 + 33286164 * (M : ℤ) ^ 6 + 1826730 * (M : ℤ) ^ 7 + 57684 * (M : ℤ) ^ 8 + 799 * (M : ℤ) ^ 9) * i11 + (327158092800 + 451774938240 * (M : ℤ) + 276564946176 * (M : ℤ) ^ 2 + 98911746168 * (M : ℤ) ^ 3 + 22902760804 * (M : ℤ) ^ 4 + 3589798842 * (M : ℤ) ^ 5 + 385964439 * (M : ℤ) ^ 6 + 28123092 * (M : ℤ) ^ 7 + 1329726 * (M : ℤ) ^ 8 + 36858 * (M : ℤ) ^ 9 + 455 * (M : ℤ) ^ 10) * i12 + (-19286346240 - 24403681728 * (M : ℤ) - 13482378576 * (M : ℤ) ^ 2 - 4271547096 * (M : ℤ) ^ 3 - 855860106 * (M : ℤ) ^ 4 - 112537851 * (M : ℤ) ^ 5 - 9717384 * (M : ℤ) ^ 6 - 531654 * (M : ℤ) ^ 7 - 16734 * (M : ℤ) ^ 8 - 231 * (M : ℤ) ^ 9) * i13 + (57160857600 + 78654631680 * (M : ℤ) + 47966700672 * (M : ℤ) ^ 2 + 17085138448 * (M : ℤ) ^ 3 + 3938977904 * (M : ℤ) ^ 4 + 614609772 * (M : ℤ) ^ 5 + 65770572 * (M : ℤ) ^ 6 + 4769112 * (M : ℤ) ^ 7 + 224376 * (M : ℤ) ^ 8 + 6188 * (M : ℤ) ^ 9 + 76 * (M : ℤ) ^ 10) * i14 + (-13618886400 - 17319964320 * (M : ℤ) - 9622782648 * (M : ℤ) ^ 2 - 3067650888 * (M : ℤ) ^ 3 - 618801498 * (M : ℤ) ^ 4 - 81961236 * (M : ℤ) ^ 5 - 7132482 * (M : ℤ) ^ 6 - 393462 * (M : ℤ) ^ 7 - 12492 * (M : ℤ) ^ 8 - 174 * (M : ℤ) ^ 9) * i15 + (-185054284800 - 253437805440 * (M : ℤ) - 153763629696 * (M : ℤ) ^ 2 - 54465953800 * (M : ℤ) ^ 3 - 12482968260 * (M : ℤ) ^ 4 - 1935563910 * (M : ℤ) ^ 5 - 205765623 * (M : ℤ) ^ 6 - 14817900 * (M : ℤ) ^ 7 - 692190 * (M : ℤ) ^ 8 - 18950 * (M : ℤ) ^ 9 - 231 * (M : ℤ) ^ 10) * i16 + (17842809600 + 22661506080 * (M : ℤ) + 12571734552 * (M : ℤ) ^ 2 + 4001143384 * (M : ℤ) ^ 3 + 805644378 * (M : ℤ) ^ 4 + 106498896 * (M : ℤ) ^ 5 + 9248148 * (M : ℤ) ^ 6 + 509016 * (M : ℤ) ^ 7 + 16122 * (M : ℤ) ^ 8 + 224 * (M : ℤ) ^ 9) * i17 + (112884710400 + 153967605120 * (M : ℤ) + 92995031808 * (M : ℤ) ^ 2 + 32779796840 * (M : ℤ) ^ 3 + 7473147500 * (M : ℤ) ^ 4 + 1152210990 * (M : ℤ) ^ 5 + 121752309 * (M : ℤ) ^ 6 + 8712060 * (M : ℤ) ^ 7 + 404250 * (M : ℤ) ^ 8 + 10990 * (M : ℤ) ^ 9 + 133 * (M : ℤ) ^ 10) * i18 + (-7823692800 - 9935130240 * (M : ℤ) - 5510707776 * (M : ℤ) ^ 2 - 1753533208 * (M : ℤ) ^ 3 - 353004624 * (M : ℤ) ^ 4 - 46652802 * (M : ℤ) ^ 5 - 4050144 * (M : ℤ) ^ 6 - 222852 * (M : ℤ) ^ 7 - 7056 * (M : ℤ) ^ 8 - 98 * (M : ℤ) ^ 9) * i19 + (-12454041600 - 17012609280 * (M : ℤ) - 10292830272 * (M : ℤ) ^ 2 - 3634814256 * (M : ℤ) ^ 3 - 830323668 * (M : ℤ) ^ 4 - 128294964 * (M : ℤ) ^ 5 - 13587903 * (M : ℤ) ^ 6 - 974664 * (M : ℤ) ^ 7 - 45342 * (M : ℤ) ^ 8 - 1236 * (M : ℤ) ^ 9 - 15 * (M : ℤ) ^ 10) * i20 + (-558835200 - 709652160 * (M : ℤ) - 393621984 * (M : ℤ) ^ 2 - 125252372 * (M : ℤ) ^ 3 - 25214616 * (M : ℤ) ^ 4 - 3332343 * (M : ℤ) ^ 5 - 289296 * (M : ℤ) ^ 6 - 15918 * (M : ℤ) ^ 7 - 504 * (M : ℤ) ^ 8 - 7 * (M : ℤ) ^ 9) * i21 + (-29059430400 - 39137253120 * (M : ℤ) - 23306951808 * (M : ℤ) ^ 2 - 8087611280 * (M : ℤ) ^ 3 - 1812169520 * (M : ℤ) ^ 4 - 274140300 * (M : ℤ) ^ 5 - 28372764 * (M : ℤ) ^ 6 - 1984920 * (M : ℤ) ^ 7 - 89880 * (M : ℤ) ^ 8 - 2380 * (M : ℤ) ^ 9 - 28 * (M : ℤ) ^ 10) * i22 + (2794176000 + 3548260800 * (M : ℤ) + 1968109920 * (M : ℤ) ^ 2 + 626261860 * (M : ℤ) ^ 3 + 126073080 * (M : ℤ) ^ 4 + 16661715 * (M : ℤ) ^ 5 + 1446480 * (M : ℤ) ^ 6 + 79590 * (M : ℤ) ^ 7 + 2520 * (M : ℤ) ^ 8 + 35 * (M : ℤ) ^ 9) * i23 + (22193740800 + 29780000640 * (M : ℤ) + 17659993536 * (M : ℤ) ^ 2 + 6098942728 * (M : ℤ) ^ 3 + 1359244384 * (M : ℤ) ^ 4 + 204383382 * (M : ℤ) ^ 5 + 21010164 * (M : ℤ) ^ 6 + 1458732 * (M : ℤ) ^ 7 + 65496 * (M : ℤ) ^ 8 + 1718 * (M : ℤ) ^ 9 + 20 * (M : ℤ) ^ 10) * i24 + (-1756339200 - 2230335360 * (M : ℤ) - 1237097664 * (M : ℤ) ^ 2 - 393650312 * (M : ℤ) ^ 3 - 79245936 * (M : ℤ) ^ 4 - 10473078 * (M : ℤ) ^ 5 - 909216 * (M : ℤ) ^ 6 - 50028 * (M : ℤ) ^ 7 - 1584 * (M : ℤ) ^ 8 - 22 * (M : ℤ) ^ 9) * i25 + (-8781696000 - 11710512000 * (M : ℤ) - 6895140480 * (M : ℤ) ^ 2 - 2361873544 * (M : ℤ) ^ 3 - 521482052 * (M : ℤ) ^ 4 - 77580006 * (M : ℤ) ^ 5 - 7878423 * (M : ℤ) ^ 6 - 539436 * (M : ℤ) ^ 7 - 23838 * (M : ℤ) ^ 8 - 614 * (M : ℤ) ^ 9 - 7 * (M : ℤ) ^ 10) * i26 + (558835200 + 709652160 * (M : ℤ) + 393621984 * (M : ℤ) ^ 2 + 125252372 * (M : ℤ) ^ 3 + 25214616 * (M : ℤ) ^ 4 + 3332343 * (M : ℤ) ^ 5 + 289296 * (M : ℤ) ^ 6 + 15918 * (M : ℤ) ^ 7 + 504 * (M : ℤ) ^ 8 + 7 * (M : ℤ) ^ 9) * i27 + (-79833600 - 101378880 * (M : ℤ) - 56231712 * (M : ℤ) ^ 2 - 17893196 * (M : ℤ) ^ 3 - 3602088 * (M : ℤ) ^ 4 - 476049 * (M : ℤ) ^ 5 - 41328 * (M : ℤ) ^ 6 - 2274 * (M : ℤ) ^ 7 - 72 * (M : ℤ) ^ 8 - (M : ℤ) ^ 9) * i28 + (-594837872640 - 791821661184 * (M : ℤ) - 466754360832 * (M : ℤ) ^ 2 - 160570382784 * (M : ℤ) ^ 3 - 35725988704 * (M : ℤ) ^ 4 - 5375396616 * (M : ℤ) ^ 5 - 554259060 * (M : ℤ) ^ 6 - 38695056 * (M : ℤ) ^ 7 - 1751496 * (M : ℤ) ^ 8 - 46440 * (M : ℤ) ^ 9 - 548 * (M : ℤ) ^ 10) * i29 + (-937346826240 - 1249805021184 * (M : ℤ) - 736802689536 * (M : ℤ) ^ 2 - 253100771008 * (M : ℤ) ^ 3 - 56141484624 * (M : ℤ) ^ 4 - 8407697688 * (M : ℤ) ^ 5 - 861445248 * (M : ℤ) ^ 6 - 59659872 * (M : ℤ) ^ 7 - 2674176 * (M : ℤ) ^ 8 - 70088 * (M : ℤ) ^ 9 - 816 * (M : ℤ) ^ 10) * i30 + (216414063360 + 273865683456 * (M : ℤ) + 151365636432 * (M : ℤ) ^ 2 + 47993845232 * (M : ℤ) ^ 3 + 9627794436 * (M : ℤ) ^ 4 + 1268073720 * (M : ℤ) ^ 5 + 109728552 * (M : ℤ) ^ 6 + 6018960 * (M : ℤ) ^ 7 + 190020 * (M : ℤ) ^ 8 + 2632 * (M : ℤ) ^ 9) * i31 + (837294796800 + 1186764272640 * (M : ℤ) + 746591322816 * (M : ℤ) ^ 2 + 274654298112 * (M : ℤ) ^ 3 + 65459473156 * (M : ℤ) ^ 4 + 10565232048 * (M : ℤ) ^ 5 + 1169895867 * (M : ℤ) ^ 6 + 87784128 * (M : ℤ) ^ 7 + 4273014 * (M : ℤ) ^ 8 + 121872 * (M : ℤ) ^ 9 + 1547 * (M : ℤ) ^ 10) * i32 + (-12576072960 - 14704068096 * (M : ℤ) - 7489695600 * (M : ℤ) ^ 2 - 2182961632 * (M : ℤ) ^ 3 - 401459148 * (M : ℤ) ^ 4 - 48337908 * (M : ℤ) ^ 5 - 3812616 * (M : ℤ) ^ 6 - 190056 * (M : ℤ) ^ 7 - 5436 * (M : ℤ) ^ 8 - 68 * (M : ℤ) ^ 9) * i33 + (216349056000 + 310502217600 * (M : ℤ) + 197805677760 * (M : ℤ) ^ 2 + 73682368136 * (M : ℤ) ^ 3 + 17777810288 * (M : ℤ) ^ 4 + 2903828214 * (M : ℤ) ^ 5 + 325268832 * (M : ℤ) ^ 6 + 24677484 * (M : ℤ) ^ 7 + 1213872 * (M : ℤ) ^ 8 + 34966 * (M : ℤ) ^ 9 + 448 * (M : ℤ) ^ 10) * i34 + (-694711987200 - 982230514560 * (M : ℤ) - 616356094464 * (M : ℤ) ^ 2 - 226164926728 * (M : ℤ) ^ 3 - 53765544364 * (M : ℤ) ^ 4 - 8655994662 * (M : ℤ) ^ 5 - 956125653 * (M : ℤ) ^ 6 - 71572332 * (M : ℤ) ^ 7 - 3475866 * (M : ℤ) ^ 8 - 98918 * (M : ℤ) ^ 9 - 1253 * (M : ℤ) ^ 10) * i35 + (440202470400 + 618878344320 * (M : ℤ) + 386095819968 * (M : ℤ) ^ 2 + 140836866744 * (M : ℤ) ^ 3 + 33281810232 * (M : ℤ) ^ 4 + 5326500186 * (M : ℤ) ^ 5 + 584919342 * (M : ℤ) ^ 6 + 43534836 * (M : ℤ) ^ 7 + 2102508 * (M : ℤ) ^ 8 + 59514 * (M : ℤ) ^ 9 + 750 * (M : ℤ) ^ 10) * i36 + (41832806400 + 59269720320 * (M : ℤ) + 37271590848 * (M : ℤ) ^ 2 + 13705876528 * (M : ℤ) ^ 3 + 3265270204 * (M : ℤ) ^ 4 + 526810452 * (M : ℤ) ^ 5 + 58311645 * (M : ℤ) ^ 6 + 4373832 * (M : ℤ) ^ 7 + 212826 * (M : ℤ) ^ 8 + 6068 * (M : ℤ) ^ 9 + 77 * (M : ℤ) ^ 10) * i37 + (-278140262400 - 388490469120 * (M : ℤ) - 240720749568 * (M : ℤ) ^ 2 - 87194311568 * (M : ℤ) ^ 3 - 20458467224 * (M : ℤ) ^ 4 - 3250677612 * (M : ℤ) ^ 5 - 354400410 * (M : ℤ) ^ 6 - 26189592 * (M : ℤ) ^ 7 - 1255956 * (M : ℤ) ^ 8 - 35308 * (M : ℤ) ^ 9 - 442 * (M : ℤ) ^ 10) * i38 + (199264665600 + 276991764480 * (M : ℤ) + 170768017152 * (M : ℤ) ^ 2 + 61530930816 * (M : ℤ) ^ 3 + 14358770448 * (M : ℤ) ^ 4 + 2268844704 * (M : ℤ) ^ 5 + 245969388 * (M : ℤ) ^ 6 + 18074304 * (M : ℤ) ^ 7 + 861912 * (M : ℤ) ^ 8 + 24096 * (M : ℤ) ^ 9 + 300 * (M : ℤ) ^ 10) * i39 + (-15008716800 - 20815568640 * (M : ℤ) - 12801897216 * (M : ℤ) ^ 2 - 4601018512 * (M : ℤ) ^ 3 - 1070842856 * (M : ℤ) ^ 4 - 168743148 * (M : ℤ) ^ 5 - 18242742 * (M : ℤ) ^ 6 - 1336728 * (M : ℤ) ^ 7 - 63564 * (M : ℤ) ^ 8 - 1772 * (M : ℤ) ^ 9 - 22 * (M : ℤ) ^ 10) * i40 + (-84623616000 - 116482809600 * (M : ℤ) - 71061428160 * (M : ℤ) ^ 2 - 25320971216 * (M : ℤ) ^ 3 - 5840144428 * (M : ℤ) ^ 4 - 911647884 * (M : ℤ) ^ 5 - 97601217 * (M : ℤ) ^ 6 - 7080504 * (M : ℤ) ^ 7 - 333282 * (M : ℤ) ^ 8 - 9196 * (M : ℤ) ^ 9 - 113 * (M : ℤ) ^ 10) * i41 + (71371238400 + 97817742720 * (M : ℤ) + 59395249728 * (M : ℤ) ^ 2 + 21057371304 * (M : ℤ) ^ 3 + 4830654312 * (M : ℤ) ^ 4 + 749775726 * (M : ℤ) ^ 5 + 79791642 * (M : ℤ) ^ 6 + 5752476 * (M : ℤ) ^ 7 + 269028 * (M : ℤ) ^ 8 + 7374 * (M : ℤ) ^ 9 + 90 * (M : ℤ) ^ 10) * i42 + (-19319731200 - 26369861760 * (M : ℤ) - 15939788544 * (M : ℤ) ^ 2 - 5623482808 * (M : ℤ) ^ 3 - 1283248804 * (M : ℤ) ^ 4 - 198051882 * (M : ℤ) ^ 5 - 20950503 * (M : ℤ) ^ 6 - 1500852 * (M : ℤ) ^ 7 - 69726 * (M : ℤ) ^ 8 - 1898 * (M : ℤ) ^ 9 - 23 * (M : ℤ) ^ 10) * i43 + (-6865689600 - 9357252480 * (M : ℤ) - 5646958272 * (M : ℤ) ^ 2 - 1988668552 * (M : ℤ) ^ 3 - 452925136 * (M : ℤ) ^ 4 - 69756918 * (M : ℤ) ^ 5 - 7362600 * (M : ℤ) ^ 6 - 526188 * (M : ℤ) ^ 7 - 24384 * (M : ℤ) ^ 8 - 662 * (M : ℤ) ^ 9 - 8 * (M : ℤ) ^ 10) * i44 + (13412044800 + 18069488640 * (M : ℤ) + 10764853056 * (M : ℤ) ^ 2 + 3737069184 * (M : ℤ) ^ 3 + 837762332 * (M : ℤ) ^ 4 + 126803376 * (M : ℤ) ^ 5 + 13131741 * (M : ℤ) ^ 6 + 919296 * (M : ℤ) ^ 7 + 41658 * (M : ℤ) ^ 8 + 1104 * (M : ℤ) ^ 9 + 13 * (M : ℤ) ^ 10) * i45 + (697617930240 + 935949129984 * (M : ℤ) + 556700200896 * (M : ℤ) ^ 2 + 193440391360 * (M : ℤ) ^ 3 + 43512254744 * (M : ℤ) ^ 4 + 6624406428 * (M : ℤ) ^ 5 + 691664340 * (M : ℤ) ^ 6 + 48932760 * (M : ℤ) ^ 7 + 2246016 * (M : ℤ) ^ 8 + 60428 * (M : ℤ) ^ 9 + 724 * (M : ℤ) ^ 10) * i46 + (-59907133440 - 105298066944 * (M : ℤ) - 79045599360 * (M : ℤ) ^ 2 - 33743933760 * (M : ℤ) ^ 3 - 9134386496 * (M : ℤ) ^ 4 - 1646031456 * (M : ℤ) ^ 5 - 200652528 * (M : ℤ) ^ 6 - 16380720 * (M : ℤ) ^ 7 - 858864 * (M : ℤ) ^ 8 - 26160 * (M : ℤ) ^ 9 - 352 * (M : ℤ) ^ 10) * i47 + (49569822720 + 61854319872 * (M : ℤ) + 33741670080 * (M : ℤ) ^ 2 + 10569059392 * (M : ℤ) ^ 3 + 2096410776 * (M : ℤ) ^ 4 + 273248820 * (M : ℤ) ^ 5 + 23417520 * (M : ℤ) ^ 6 + 1273128 * (M : ℤ) ^ 7 + 39864 * (M : ℤ) ^ 8 + 548 * (M : ℤ) ^ 9) * i48 + (-424235750400 - 611296110720 * (M : ℤ) - 390968719488 * (M : ℤ) ^ 2 - 146199069752 * (M : ℤ) ^ 3 - 35406410796 * (M : ℤ) ^ 4 - 5804022378 * (M : ℤ) ^ 5 - 652345533 * (M : ℤ) ^ 6 - 49651188 * (M : ℤ) ^ 7 - 2449674 * (M : ℤ) ^ 8 - 70762 * (M : ℤ) ^ 9 - 909 * (M : ℤ) ^ 10) * i49 + (180177592320 + 226193329152 * (M : ℤ) + 124123233792 * (M : ℤ) ^ 2 + 39103910400 * (M : ℤ) ^ 3 + 7799433072 * (M : ℤ) ^ 4 + 1021983960 * (M : ℤ) ^ 5 + 88027008 * (M : ℤ) ^ 6 + 4808640 * (M : ℤ) ^ 7 + 151248 * (M : ℤ) ^ 8 + 2088 * (M : ℤ) ^ 9) * i50 + (372343910400 + 533105464320 * (M : ℤ) + 338805759168 * (M : ℤ) ^ 2 + 125908808704 * (M : ℤ) ^ 3 + 30309501412 * (M : ℤ) ^ 4 + 4939868976 * (M : ℤ) ^ 5 + 552170787 * (M : ℤ) ^ 6 + 41808576 * (M : ℤ) ^ 7 + 2052678 * (M : ℤ) ^ 8 + 59024 * (M : ℤ) ^ 9 + 755 * (M : ℤ) ^ 10) * i51 + (-38160460800 - 52849952640 * (M : ℤ) - 32454596736 * (M : ℤ) ^ 2 - 11645691848 * (M : ℤ) ^ 3 - 2705923844 * (M : ℤ) ^ 4 - 425666262 * (M : ℤ) ^ 5 - 45937479 * (M : ℤ) ^ 6 - 3360012 * (M : ℤ) ^ 7 - 159486 * (M : ℤ) ^ 8 - 4438 * (M : ℤ) ^ 9 - 55 * (M : ℤ) ^ 10) * i52 + (-212676710400 - 304082449920 * (M : ℤ) - 192988683648 * (M : ℤ) ^ 2 - 71622183456 * (M : ℤ) ^ 3 - 17218463928 * (M : ℤ) ^ 4 - 2802684024 * (M : ℤ) ^ 5 - 312894666 * (M : ℤ) ^ 6 - 23663664 * (M : ℤ) ^ 7 - 1160532 * (M : ℤ) ^ 8 - 33336 * (M : ℤ) ^ 9 - 426 * (M : ℤ) ^ 10) * i53 + (203895014400 + 289657595520 * (M : ℤ) + 182646661248 * (M : ℤ) ^ 2 + 67348431704 * (M : ℤ) ^ 3 + 16088613212 * (M : ℤ) ^ 4 + 2602633026 * (M : ℤ) ^ 5 + 288830577 * (M : ℤ) ^ 6 + 21719076 * (M : ℤ) ^ 7 + 1059378 * (M : ℤ) ^ 8 + 30274 * (M : ℤ) ^ 9 + 385 * (M : ℤ) ^ 10) * i54 + (-37042790400 - 52228984320 * (M : ℤ) - 32681141568 * (M : ℤ) ^ 2 - 11957504224 * (M : ℤ) ^ 3 - 2834426572 * (M : ℤ) ^ 4 - 455022456 * (M : ℤ) ^ 5 - 50119377 * (M : ℤ) ^ 6 - 3741456 * (M : ℤ) ^ 7 - 181218 * (M : ℤ) ^ 8 - 5144 * (M : ℤ) ^ 9 - 65 * (M : ℤ) ^ 10) * i55 + (-93884313600 - 132314273280 * (M : ℤ) - 82754629632 * (M : ℤ) ^ 2 - 30264399264 * (M : ℤ) ^ 3 - 7170539632 * (M : ℤ) ^ 4 - 1150576056 * (M : ℤ) ^ 5 - 126673764 * (M : ℤ) ^ 6 - 9452016 * (M : ℤ) ^ 7 - 457608 * (M : ℤ) ^ 8 - 12984 * (M : ℤ) ^ 9 - 164 * (M : ℤ) ^ 10) * i56 + (99632332800 + 139693386240 * (M : ℤ) + 86904691776 * (M : ℤ) ^ 2 + 31608941088 * (M : ℤ) ^ 3 + 7447783164 * (M : ℤ) ^ 4 + 1188453672 * (M : ℤ) ^ 5 + 130125429 * (M : ℤ) ^ 6 + 9657072 * (M : ℤ) ^ 7 + 465066 * (M : ℤ) ^ 8 + 13128 * (M : ℤ) ^ 9 + 165 * (M : ℤ) ^ 10) * i57 + (-28261094400 - 39480635520 * (M : ℤ) - 24468075648 * (M : ℤ) ^ 2 - 8864618424 * (M : ℤ) ^ 3 - 2080332972 * (M : ℤ) ^ 4 - 330615306 * (M : ℤ) ^ 5 - 36052317 * (M : ℤ) ^ 6 - 2664756 * (M : ℤ) ^ 7 - 127818 * (M : ℤ) ^ 8 - 3594 * (M : ℤ) ^ 9 - 45 * (M : ℤ) ^ 10) * i58 + (-32572108800 - 45034928640 * (M : ℤ) - 27605966976 * (M : ℤ) ^ 2 - 9887082720 * (M : ℤ) ^ 3 - 2292738920 * (M : ℤ) ^ 4 - 359924040 * (M : ℤ) ^ 5 - 38760078 * (M : ℤ) ^ 6 - 2828880 * (M : ℤ) ^ 7 - 133980 * (M : ℤ) ^ 8 - 3720 * (M : ℤ) ^ 9 - 46 * (M : ℤ) ^ 10) * i59 + (45185817600 + 62090628480 * (M : ℤ) + 37808502912 * (M : ℤ) ^ 2 + 13445219944 * (M : ℤ) ^ 3 + 3094480372 * (M : ℤ) ^ 4 + 481966926 * (M : ℤ) ^ 5 + 51478539 * (M : ℤ) ^ 6 + 3725436 * (M : ℤ) ^ 7 + 174918 * (M : ℤ) ^ 8 + 4814 * (M : ℤ) ^ 9 + 59 * (M : ℤ) ^ 10) * i60 + (-26185420800 - 35727114240 * (M : ℤ) - 21586746816 * (M : ℤ) ^ 2 - 7612151360 * (M : ℤ) ^ 3 - 1736173940 * (M : ℤ) ^ 4 - 267808800 * (M : ℤ) ^ 5 - 28313103 * (M : ℤ) ^ 6 - 2027040 * (M : ℤ) ^ 7 - 94110 * (M : ℤ) ^ 8 - 2560 * (M : ℤ) ^ 9 - 31 * (M : ℤ) ^ 10) * i61 + (6546355200 + 8712236160 * (M : ℤ) + 5117894784 * (M : ℤ) ^ 2 + 1748400632 * (M : ℤ) ^ 3 + 384837196 * (M : ℤ) ^ 4 + 57046458 * (M : ℤ) ^ 5 + 5769141 * (M : ℤ) ^ 6 + 393108 * (M : ℤ) ^ 7 + 17274 * (M : ℤ) ^ 8 + 442 * (M : ℤ) ^ 9 + 5 * (M : ℤ) ^ 10) * i62 + (-23630745600 - 32275422720 * (M : ℤ) - 19653077376 * (M : ℤ) ^ 2 - 7013771776 * (M : ℤ) ^ 3 - 1623079552 * (M : ℤ) ^ 4 - 254385600 * (M : ℤ) ^ 5 - 27345192 * (M : ℤ) ^ 6 - 1991064 * (M : ℤ) ^ 7 - 94008 * (M : ℤ) ^ 8 - 2600 * (M : ℤ) ^ 9 - 32 * (M : ℤ) ^ 10) * i63 + (145744220160 + 198048646656 * (M : ℤ) + 119671841664 * (M : ℤ) ^ 2 + 42365528960 * (M : ℤ) ^ 3 + 9734902944 * (M : ℤ) ^ 4 + 1517686464 * (M : ℤ) ^ 5 + 162628704 * (M : ℤ) ^ 6 + 11830560 * (M : ℤ) ^ 7 + 559296 * (M : ℤ) ^ 8 + 15520 * (M : ℤ) ^ 9 + 192 * (M : ℤ) ^ 10) * i64 + (-63419811840 - 79320847104 * (M : ℤ) - 43398123072 * (M : ℤ) ^ 2 - 13640206208 * (M : ℤ) ^ 3 - 2715640776 * (M : ℤ) ^ 4 - 355342332 * (M : ℤ) ^ 5 - 30574728 * (M : ℤ) ^ 6 - 1668912 * (M : ℤ) ^ 7 - 52464 * (M : ℤ) ^ 8 - 724 * (M : ℤ) ^ 9) * i65 + (-42950476800 - 62684864640 * (M : ℤ) - 40593306816 * (M : ℤ) ^ 2 - 15362174072 * (M : ℤ) ^ 3 - 3763029336 * (M : ℤ) ^ 4 - 623527338 * (M : ℤ) ^ 5 - 70791462 * (M : ℤ) ^ 6 - 5438868 * (M : ℤ) ^ 7 - 270684 * (M : ℤ) ^ 8 - 7882 * (M : ℤ) ^ 9 - 102 * (M : ℤ) ^ 10) * i66 + (-34424248320 - 43189800192 * (M : ℤ) - 23712726336 * (M : ℤ) ^ 2 - 7479647200 * (M : ℤ) ^ 3 - 1494309672 * (M : ℤ) ^ 4 - 196173924 * (M : ℤ) ^ 5 - 16930944 * (M : ℤ) ^ 6 - 926760 * (M : ℤ) ^ 7 - 29208 * (M : ℤ) ^ 8 - 404 * (M : ℤ) ^ 9) * i67 + (-83505945600 - 122328362880 * (M : ℤ) - 79499662272 * (M : ℤ) ^ 2 - 30187552264 * (M : ℤ) ^ 3 - 7417996032 * (M : ℤ) ^ 4 - 1232773206 * (M : ℤ) ^ 5 - 140343084 * (M : ℤ) ^ 6 - 10809516 * (M : ℤ) ^ 7 - 539208 * (M : ℤ) ^ 8 - 15734 * (M : ℤ) ^ 9 - 204 * (M : ℤ) ^ 10) * i68 + (121506739200 + 176173061760 * (M : ℤ) + 113362478784 * (M : ℤ) ^ 2 + 42640933400 * (M : ℤ) ^ 3 + 10385113640 * (M : ℤ) ^ 4 + 1711518690 * (M : ℤ) ^ 5 + 193338642 * (M : ℤ) ^ 6 + 14784900 * (M : ℤ) ^ 7 + 732660 * (M : ℤ) ^ 8 + 21250 * (M : ℤ) ^ 9 + 274 * (M : ℤ) ^ 10) * i69 + (-46942156800 - 67274807040 * (M : ℤ) - 42796619136 * (M : ℤ) ^ 2 - 15919443600 * (M : ℤ) ^ 3 - 3835774560 * (M : ℤ) ^ 4 - 625717260 * (M : ℤ) ^ 5 - 70001568 * (M : ℤ) ^ 6 - 5304600 * (M : ℤ) ^ 7 - 260640 * (M : ℤ) ^ 8 - 7500 * (M : ℤ) ^ 9 - 96 * (M : ℤ) ^ 10) * i70 + (-45824486400 - 66653838720 * (M : ℤ) - 43023163968 * (M : ℤ) ^ 2 - 16231255976 * (M : ℤ) ^ 3 - 3964277288 * (M : ℤ) ^ 4 - 655073454 * (M : ℤ) ^ 5 - 74183466 * (M : ℤ) ^ 6 - 5686044 * (M : ℤ) ^ 7 - 282372 * (M : ℤ) ^ 8 - 8206 * (M : ℤ) ^ 9 - 106 * (M : ℤ) ^ 10) * i71 + (72967910400 + 105114337920 * (M : ℤ) + 67210890048 * (M : ℤ) ^ 2 + 25126528216 * (M : ℤ) ^ 3 + 6083647008 * (M : ℤ) ^ 4 + 997034514 * (M : ℤ) ^ 5 + 112037436 * (M : ℤ) ^ 6 + 8525604 * (M : ℤ) ^ 7 + 420552 * (M : ℤ) ^ 8 + 12146 * (M : ℤ) ^ 9 + 156 * (M : ℤ) ^ 10) * i72 + (-31294771200 - 44849871360 * (M : ℤ) - 28531079424 * (M : ℤ) ^ 2 - 10612962400 * (M : ℤ) ^ 3 - 2557183040 * (M : ℤ) ^ 4 - 417144840 * (M : ℤ) ^ 5 - 46667712 * (M : ℤ) ^ 6 - 3536400 * (M : ℤ) ^ 7 - 173760 * (M : ℤ) ^ 8 - 5000 * (M : ℤ) ^ 9 - 64 * (M : ℤ) ^ 10) * i73 + (-22513075200 - 32101522560 * (M : ℤ) - 20318013504 * (M : ℤ) ^ 2 - 7520076600 * (M : ℤ) ^ 3 - 1803089440 * (M : ℤ) ^ 4 - 292737690 * (M : ℤ) ^ 5 - 32600652 * (M : ℤ) ^ 6 - 2459700 * (M : ℤ) ^ 7 - 120360 * (M : ℤ) ^ 8 - 3450 * (M : ℤ) ^ 9 - 44 * (M : ℤ) ^ 10) * i74 + (38799129600 + 55177822080 * (M : ℤ) + 34830649152 * (M : ℤ) ^ 2 + 12857239944 * (M : ℤ) ^ 3 + 3074711272 * (M : ℤ) ^ 4 + 497914326 * (M : ℤ) ^ 5 + 55313034 * (M : ℤ) ^ 6 + 4163436 * (M : ℤ) ^ 7 + 203268 * (M : ℤ) ^ 8 + 5814 * (M : ℤ) ^ 9 + 74 * (M : ℤ) ^ 10) * i75 + (-15647385600 - 22424935680 * (M : ℤ) - 14265539712 * (M : ℤ) ^ 2 - 5306481200 * (M : ℤ) ^ 3 - 1278591520 * (M : ℤ) ^ 4 - 208572420 * (M : ℤ) ^ 5 - 23333856 * (M : ℤ) ^ 6 - 1768200 * (M : ℤ) ^ 7 - 86880 * (M : ℤ) ^ 8 - 2500 * (M : ℤ) ^ 9 - 32 * (M : ℤ) ^ 10) * i76 + (-13571712000 - 18671414400 * (M : ℤ) - 11384210880 * (M : ℤ) ^ 2 - 4054014136 * (M : ℤ) ^ 3 - 934432488 * (M : ℤ) ^ 4 - 145765914 * (M : ℤ) ^ 5 - 15594642 * (M : ℤ) ^ 6 - 1130484 * (M : ℤ) ^ 7 - 53172 * (M : ℤ) ^ 8 - 1466 * (M : ℤ) ^ 9 - 18 * (M : ℤ) ^ 10) * i77 + (19000396800 + 26363514240 * (M : ℤ) + 16221756096 * (M : ℤ) ^ 2 + 5833068584 * (M : ℤ) ^ 3 + 1358306432 * (M : ℤ) ^ 4 + 214158126 * (M : ℤ) ^ 5 + 23165436 * (M : ℤ) ^ 6 + 1698396 * (M : ℤ) ^ 7 + 80808 * (M : ℤ) ^ 8 + 2254 * (M : ℤ) ^ 9 + 28 * (M : ℤ) ^ 10) * i78 + (-19639065600 - 27014878080 * (M : ℤ) - 16468852032 * (M : ℤ) ^ 2 - 5863750728 * (M : ℤ) ^ 3 - 1351336744 * (M : ℤ) ^ 4 - 210762342 * (M : ℤ) ^ 5 - 22543962 * (M : ℤ) ^ 6 - 1633932 * (M : ℤ) ^ 7 - 76836 * (M : ℤ) ^ 8 - 2118 * (M : ℤ) ^ 9 - 26 * (M : ℤ) ^ 10) * i79 + (-43110144000 - 57379104000 * (M : ℤ) - 34010003520 * (M : ℤ) ^ 2 - 11823299136 * (M : ℤ) ^ 3 - 2670140208 * (M : ℤ) ^ 4 - 409400544 * (M : ℤ) ^ 5 - 43168272 * (M : ℤ) ^ 6 - 3091584 * (M : ℤ) ^ 7 - 143952 * (M : ℤ) ^ 8 - 3936 * (M : ℤ) ^ 9 - 48 * (M : ℤ) ^ 10) * i80 + (-19160064000 - 23372928000 * (M : ℤ) - 12518565120 * (M : ℤ) ^ 2 - 3863847936 * (M : ℤ) ^ 3 - 757412544 * (M : ℤ) ^ 4 - 97798848 * (M : ℤ) ^ 5 - 8319360 * (M : ℤ) ^ 6 - 449664 * (M : ℤ) ^ 7 - 14016 * (M : ℤ) ^ 8 - 192 * (M : ℤ) ^ 9) * i81 + (2363074560 + 2991234816 * (M : ℤ) + 1666184256 * (M : ℤ) ^ 2 + 534758752 * (M : ℤ) ^ 3 + 108832080 * (M : ℤ) ^ 4 + 14555352 * (M : ℤ) ^ 5 + 1278984 * (M : ℤ) ^ 6 + 71208 * (M : ℤ) ^ 7 + 2280 * (M : ℤ) ^ 8 + 32 * (M : ℤ) ^ 9) * i82 + (38958796800 + 56977251840 * (M : ℤ) + 36970690176 * (M : ℤ) ^ 2 + 14017660576 * (M : ℤ) ^ 3 + 3439779368 * (M : ℤ) ^ 4 + 570908184 * (M : ℤ) ^ 5 + 64916670 * (M : ℤ) ^ 6 + 4994544 * (M : ℤ) ^ 7 + 248892 * (M : ℤ) ^ 8 + 7256 * (M : ℤ) ^ 9 + 94 * (M : ℤ) ^ 10) * i83 + (-19670999040 - 24270833664 * (M : ℤ) - 13120983936 * (M : ℤ) ^ 2 - 4080874016 * (M : ℤ) ^ 3 - 805027776 * (M : ℤ) ^ 4 - 104494488 * (M : ℤ) ^ 5 - 8928024 * (M : ℤ) ^ 6 - 484344 * (M : ℤ) ^ 7 - 15144 * (M : ℤ) ^ 8 - 208 * (M : ℤ) ^ 9) * i84 + (-24588748800 - 35855043840 * (M : ℤ) - 23199342336 * (M : ℤ) ^ 2 - 8772543664 * (M : ℤ) ^ 3 - 2147248472 * (M : ℤ) ^ 4 - 355544196 * (M : ℤ) ^ 5 - 40339866 * (M : ℤ) ^ 6 - 3097416 * (M : ℤ) ^ 7 - 154068 * (M : ℤ) ^ 8 - 4484 * (M : ℤ) ^ 9 - 58 * (M : ℤ) ^ 10) * i85 + (-8941363200 - 13430108160 * (M : ℤ) - 8933802624 * (M : ℤ) ^ 2 - 3466062464 * (M : ℤ) ^ 3 - 868656952 * (M : ℤ) ^ 4 - 146971776 * (M : ℤ) ^ 5 - 17006010 * (M : ℤ) ^ 6 - 1329216 * (M : ℤ) ^ 7 - 67188 * (M : ℤ) ^ 8 - 1984 * (M : ℤ) ^ 9 - 26 * (M : ℤ) ^ 10) * i86 + (28740096000 + 42244416000 * (M : ℤ) + 27542695680 * (M : ℤ) ^ 2 + 10490233824 * (M : ℤ) ^ 3 + 2585061792 * (M : ℤ) ^ 4 + 430727976 * (M : ℤ) ^ 5 + 49153608 * (M : ℤ) ^ 6 + 3794256 * (M : ℤ) ^ 7 + 189648 * (M : ℤ) ^ 8 + 5544 * (M : ℤ) ^ 9 + 72 * (M : ℤ) ^ 10) * i87 + (-19798732800 - 28814307840 * (M : ℤ) - 18608893056 * (M : ℤ) ^ 2 - 7024171360 * (M : ℤ) ^ 3 - 1716404840 * (M : ℤ) ^ 4 - 283756200 * (M : ℤ) ^ 5 - 32147598 * (M : ℤ) ^ 6 - 2465040 * (M : ℤ) ^ 7 - 122460 * (M : ℤ) ^ 8 - 3560 * (M : ℤ) ^ 9 - 46 * (M : ℤ) ^ 10) * i88 + (-4151347200 - 6389372160 * (M : ℤ) - 4343353344 * (M : ℤ) ^ 2 - 1717690160 * (M : ℤ) ^ 3 - 437813320 * (M : ℤ) ^ 4 - 75183780 * (M : ℤ) ^ 5 - 8813742 * (M : ℤ) ^ 6 - 696840 * (M : ℤ) ^ 7 - 35580 * (M : ℤ) ^ 8 - 1060 * (M : ℤ) ^ 9 - 14 * (M : ℤ) ^ 10) * i89 + (19160064000 + 28162944000 * (M : ℤ) + 18361797120 * (M : ℤ) ^ 2 + 6993489216 * (M : ℤ) ^ 3 + 1723374528 * (M : ℤ) ^ 4 + 287151984 * (M : ℤ) ^ 5 + 32769072 * (M : ℤ) ^ 6 + 2529504 * (M : ℤ) ^ 7 + 126432 * (M : ℤ) ^ 8 + 3696 * (M : ℤ) ^ 9 + 48 * (M : ℤ) ^ 10) * i90 + (-15008716800 - 21773571840 * (M : ℤ) - 14018443776 * (M : ℤ) ^ 2 - 5275799056 * (M : ℤ) ^ 3 - 1285561208 * (M : ℤ) ^ 4 - 211968204 * (M : ℤ) ^ 5 - 23955330 * (M : ℤ) ^ 6 - 1832664 * (M : ℤ) ^ 7 - 90852 * (M : ℤ) ^ 8 - 2636 * (M : ℤ) ^ 9 - 34 * (M : ℤ) ^ 10) * i91 + (638668800 + 651363840 * (M : ℤ) + 247095936 * (M : ℤ) ^ 2 + 30682144 * (M : ℤ) ^ 3 - 6969688 * (M : ℤ) ^ 4 - 3395784 * (M : ℤ) ^ 5 - 621474 * (M : ℤ) ^ 6 - 64464 * (M : ℤ) ^ 7 - 3972 * (M : ℤ) ^ 8 - 136 * (M : ℤ) ^ 9 - 2 * (M : ℤ) ^ 10) * i92 + (9580032000 + 14081472000 * (M : ℤ) + 9180898560 * (M : ℤ) ^ 2 + 3496744608 * (M : ℤ) ^ 3 + 861687264 * (M : ℤ) ^ 4 + 143575992 * (M : ℤ) ^ 5 + 16384536 * (M : ℤ) ^ 6 + 1264752 * (M : ℤ) ^ 7 + 63216 * (M : ℤ) ^ 8 + 1848 * (M : ℤ) ^ 9 + 24 * (M : ℤ) ^ 10) * i93 + (-10218700800 - 14732835840 * (M : ℤ) - 9427994496 * (M : ℤ) ^ 2 - 3527426752 * (M : ℤ) ^ 3 - 854717576 * (M : ℤ) ^ 4 - 140180208 * (M : ℤ) ^ 5 - 15763062 * (M : ℤ) ^ 6 - 1200288 * (M : ℤ) ^ 7 - 59244 * (M : ℤ) ^ 8 - 1712 * (M : ℤ) ^ 9 - 22 * (M : ℤ) ^ 10) * i94 + (5428684800 + 7692099840 * (M : ℤ) + 4837545216 * (M : ℤ) ^ 2 + 1779054448 * (M : ℤ) ^ 3 + 423873944 * (M : ℤ) ^ 4 + 68392212 * (M : ℤ) ^ 5 + 7570794 * (M : ℤ) ^ 6 + 567912 * (M : ℤ) ^ 7 + 27636 * (M : ℤ) ^ 8 + 788 * (M : ℤ) ^ 9 + 10 * (M : ℤ) ^ 10) * i95 + (-638668800 - 651363840 * (M : ℤ) - 247095936 * (M : ℤ) ^ 2 - 30682144 * (M : ℤ) ^ 3 + 6969688 * (M : ℤ) ^ 4 + 3395784 * (M : ℤ) ^ 5 + 621474 * (M : ℤ) ^ 6 + 64464 * (M : ℤ) ^ 7 + 3972 * (M : ℤ) ^ 8 + 136 * (M : ℤ) ^ 9 + 2 * (M : ℤ) ^ 10) * i96 + (4790016000 + 5843232000 * (M : ℤ) + 3129641280 * (M : ℤ) ^ 2 + 965961984 * (M : ℤ) ^ 3 + 189353136 * (M : ℤ) ^ 4 + 24449712 * (M : ℤ) ^ 5 + 2079840 * (M : ℤ) ^ 6 + 112416 * (M : ℤ) ^ 7 + 3504 * (M : ℤ) ^ 8 + 48 * (M : ℤ) ^ 9) * i97 + (-4790016000 - 7040736000 * (M : ℤ) - 4590449280 * (M : ℤ) ^ 2 - 1748372304 * (M : ℤ) ^ 3 - 430843632 * (M : ℤ) ^ 4 - 71787996 * (M : ℤ) ^ 5 - 8192268 * (M : ℤ) ^ 6 - 632376 * (M : ℤ) ^ 7 - 31608 * (M : ℤ) ^ 8 - 924 * (M : ℤ) ^ 9 - 12 * (M : ℤ) ^ 10) * i98 + (4790016000 + 5843232000 * (M : ℤ) + 3129641280 * (M : ℤ) ^ 2 + 965961984 * (M : ℤ) ^ 3 + 189353136 * (M : ℤ) ^ 4 + 24449712 * (M : ℤ) ^ 5 + 2079840 * (M : ℤ) ^ 6 + 112416 * (M : ℤ) ^ 7 + 3504 * (M : ℤ) ^ 8 + 48 * (M : ℤ) ^ 9) * i99 + (4790016000 + 7040736000 * (M : ℤ) + 4590449280 * (M : ℤ) ^ 2 + 1748372304 * (M : ℤ) ^ 3 + 430843632 * (M : ℤ) ^ 4 + 71787996 * (M : ℤ) ^ 5 + 8192268 * (M : ℤ) ^ 6 + 632376 * (M : ℤ) ^ 7 + 31608 * (M : ℤ) ^ 8 + 924 * (M : ℤ) ^ 9 + 12 * (M : ℤ) ^ 10) * i100 + (-4790016000 - 7040736000 * (M : ℤ) - 4590449280 * (M : ℤ) ^ 2 - 1748372304 * (M : ℤ) ^ 3 - 430843632 * (M : ℤ) ^ 4 - 71787996 * (M : ℤ) ^ 5 - 8192268 * (M : ℤ) ^ 6 - 632376 * (M : ℤ) ^ 7 - 31608 * (M : ℤ) ^ 8 - 924 * (M : ℤ) ^ 9 - 12 * (M : ℤ) ^ 10) * i101 + (4790016000 + 7040736000 * (M : ℤ) + 4590449280 * (M : ℤ) ^ 2 + 1748372304 * (M : ℤ) ^ 3 + 430843632 * (M : ℤ) ^ 4 + 71787996 * (M : ℤ) ^ 5 + 8192268 * (M : ℤ) ^ 6 + 632376 * (M : ℤ) ^ 7 + 31608 * (M : ℤ) ^ 8 + 924 * (M : ℤ) ^ 9 + 12 * (M : ℤ) ^ 10) * i102 + (-4790016000 - 7040736000 * (M : ℤ) - 4590449280 * (M : ℤ) ^ 2 - 1748372304 * (M : ℤ) ^ 3 - 430843632 * (M : ℤ) ^ 4 - 71787996 * (M : ℤ) ^ 5 - 8192268 * (M : ℤ) ^ 6 - 632376 * (M : ℤ) ^ 7 - 31608 * (M : ℤ) ^ 8 - 924 * (M : ℤ) ^ 9 - 12 * (M : ℤ) ^ 10) * i103 + (4790016000 + 7040736000 * (M : ℤ) + 4590449280 * (M : ℤ) ^ 2 + 1748372304 * (M : ℤ) ^ 3 + 430843632 * (M : ℤ) ^ 4 + 71787996 * (M : ℤ) ^ 5 + 8192268 * (M : ℤ) ^ 6 + 632376 * (M : ℤ) ^ 7 + 31608 * (M : ℤ) ^ 8 + 924 * (M : ℤ) ^ 9 + 12 * (M : ℤ) ^ 10) * i104 + (-4790016000 - 7040736000 * (M : ℤ) - 4590449280 * (M : ℤ) ^ 2 - 1748372304 * (M : ℤ) ^ 3 - 430843632 * (M : ℤ) ^ 4 - 71787996 * (M : ℤ) ^ 5 - 8192268 * (M : ℤ) ^ 6 - 632376 * (M : ℤ) ^ 7 - 31608 * (M : ℤ) ^ 8 - 924 * (M : ℤ) ^ 9 - 12 * (M : ℤ) ^ 10) * i105 + (4790016000 + 7040736000 * (M : ℤ) + 4590449280 * (M : ℤ) ^ 2 + 1748372304 * (M : ℤ) ^ 3 + 430843632 * (M : ℤ) ^ 4 + 71787996 * (M : ℤ) ^ 5 + 8192268 * (M : ℤ) ^ 6 + 632376 * (M : ℤ) ^ 7 + 31608 * (M : ℤ) ^ 8 + 924 * (M : ℤ) ^ 9 + 12 * (M : ℤ) ^ 10) * i106 + (-4790016000 - 7040736000 * (M : ℤ) - 4590449280 * (M : ℤ) ^ 2 - 1748372304 * (M : ℤ) ^ 3 - 430843632 * (M : ℤ) ^ 4 - 71787996 * (M : ℤ) ^ 5 - 8192268 * (M : ℤ) ^ 6 - 632376 * (M : ℤ) ^ 7 - 31608 * (M : ℤ) ^ 8 - 924 * (M : ℤ) ^ 9 - 12 * (M : ℤ) ^ 10) * i107 + (4790016000 + 7040736000 * (M : ℤ) + 4590449280 * (M : ℤ) ^ 2 + 1748372304 * (M : ℤ) ^ 3 + 430843632 * (M : ℤ) ^ 4 + 71787996 * (M : ℤ) ^ 5 + 8192268 * (M : ℤ) ^ 6 + 632376 * (M : ℤ) ^ 7 + 31608 * (M : ℤ) ^ 8 + 924 * (M : ℤ) ^ 9 + 12 * (M : ℤ) ^ 10) * i108

end OMA.P

theorem OMA.solution : type_of% @OMA.S_oeis_a026154.main :=
  OMA.P.part0
