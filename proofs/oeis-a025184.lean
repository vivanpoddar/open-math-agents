import OMAStatements.S_oeis_a025184
import Mathlib

open OMA.S_oeis_a025184 Polynomial

namespace OMA.P

/-- trinomial coefficients -/
noncomputable def c (m j : ℕ) : ℤ := ((1 + X + X ^ 2 : ℤ[X]) ^ m).coeff j

lemma cB (m j : ℕ) : c (m + 1) (j + 2) = c m (j + 2) + c m (j + 1) + c m j := by
  unfold c
  rw [pow_succ, mul_add, mul_add, mul_one, coeff_add, coeff_add, coeff_mul_X, coeff_mul_X_pow]

lemma cB1 (m : ℕ) : c (m + 1) 1 = c m 1 + c m 0 := by
  unfold c
  have h1 : coeff ((1 + X + X ^ 2 : ℤ[X]) ^ m * X) 1 = coeff ((1 + X + X ^ 2 : ℤ[X]) ^ m) 0 :=
    coeff_mul_X _ 0
  have h2 : coeff ((1 + X + X ^ 2 : ℤ[X]) ^ m * X ^ 2) 1 = 0 := by
    rw [coeff_mul_X_pow']; simp
  rw [pow_succ, mul_add, mul_add, mul_one, coeff_add, coeff_add, h1, h2, add_zero]

lemma cB0 (m : ℕ) : c (m + 1) 0 = c m 0 := by
  unfold c
  have h1 : coeff ((1 + X + X ^ 2 : ℤ[X]) ^ m * X) 0 = 0 := coeff_mul_X_zero _
  have h2 : coeff ((1 + X + X ^ 2 : ℤ[X]) ^ m * X ^ 2) 0 = 0 := by
    rw [coeff_mul_X_pow']; simp
  rw [pow_succ, mul_add, mul_add, mul_one, coeff_add, coeff_add, h1, h2, add_zero, add_zero]

lemma coeff_theta (p : ℤ[X]) (k : ℕ) : (X * derivative p).coeff k = (k : ℤ) * p.coeff k := by
  rcases k with _ | k
  · simp
  · rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

lemma hd (m : ℕ) : (1 + X + X ^ 2 : ℤ[X]) * derivative ((1 + X + X ^ 2 : ℤ[X]) ^ m)
    = C (m : ℤ) * ((1 + X + X ^ 2 : ℤ[X]) ^ m + C 2 * (X * (1 + X + X ^ 2 : ℤ[X]) ^ m)) := by
  rcases m with _ | k
  · simp
  · have hp : derivative (1 + X + X ^ 2 : ℤ[X]) = 1 + C 2 * X := by
      simp only [derivative_add, derivative_one, derivative_X, derivative_X_pow, zero_add]
      norm_num
    rw [derivative_pow, hp]
    simp only [Nat.add_sub_cancel]
    push_cast
    ring

lemma hde (m : ℕ) : (1 + X + X ^ 2 : ℤ[X]) * derivative ((1 + X + X ^ 2 : ℤ[X]) ^ m)
    = derivative ((1 + X + X ^ 2 : ℤ[X]) ^ m)
      + X * derivative ((1 + X + X ^ 2 : ℤ[X]) ^ m)
      + X * (X * derivative ((1 + X + X ^ 2 : ℤ[X]) ^ m)) := by ring

lemma cA (m j : ℕ) : ((j : ℤ) + 2) * c m (j + 2) + ((j : ℤ) + 1) * c m (j + 1) + (j : ℤ) * c m j
    = (m : ℤ) * c m (j + 1) + 2 * (m : ℤ) * c m j := by
  have h := congrArg (fun p : ℤ[X] => p.coeff (j + 1)) (hd m)
  simp only [hde, coeff_add, coeff_C_mul, coeff_X_mul, coeff_theta, coeff_derivative] at h
  unfold c
  push_cast at h ⊢
  linear_combination h

lemma cA0 (m : ℕ) : c m 1 = (m : ℤ) * c m 0 := by
  have h := congrArg (fun p : ℤ[X] => p.coeff 0) (hd m)
  simp only [hde, coeff_add, coeff_C_mul, coeff_X_mul_zero, coeff_derivative, mul_coeff_zero,
    coeff_X_zero, coeff_C_zero, zero_mul, mul_zero, add_zero] at h
  unfold c
  push_cast at h ⊢
  linear_combination h

/-- trinomial coefficients with integer index (zero for negative index) -/
noncomputable def cz (m : ℕ) (j : ℤ) : ℤ := if 0 ≤ j then c m j.toNat else 0

lemma cz_nat (m j : ℕ) : cz m (j : ℤ) = c m j := by simp [cz]

lemma cz_neg (m : ℕ) (j : ℤ) (h : j < 0) : cz m j = 0 := by simp [cz, not_le.mpr h]

lemma cz_e0 (m : ℕ) : cz m 0 = c m 0 := by
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by norm_num, cz_nat]

lemma cz_e1 (m : ℕ) : cz m 1 = c m 1 := by
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by norm_num, cz_nat]

lemma cz_e (m k : ℕ) (j : ℤ) (h : j = k) : cz m j = c m k := by
  subst h
  exact cz_nat m k

lemma zB (L : ℕ) (j : ℤ) : cz (L + 1) j = cz L j + cz L (j - 1) + cz L (j - 2) := by
  rcases lt_or_ge j 0 with h | h
  · rw [cz_neg _ _ h, cz_neg _ _ h, cz_neg _ _ (by omega), cz_neg _ _ (by omega)]
    ring
  · obtain rfl | rfl | h2 : j = 0 ∨ j = 1 ∨ 2 ≤ j := by omega
    · have z1 : cz L ((0 : ℤ) - 1) = 0 := cz_neg _ _ (by norm_num)
      have z2 : cz L ((0 : ℤ) - 2) = 0 := cz_neg _ _ (by norm_num)
      rw [z1, z2, cz_e0, cz_e0, cB0]
      ring
    · have z2 : cz L ((1 : ℤ) - 2) = 0 := cz_neg _ _ (by norm_num)
      have e : cz L ((1 : ℤ) - 1) = c L 0 := cz_e L 0 _ (by norm_num)
      rw [z2, e, cz_e1, cz_e1, cB1]
      ring
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = (k : ℤ) + 2 := ⟨(j - 2).toNat, by omega⟩
      rw [cz_e (L + 1) (k + 2) _ (by push_cast; ring), cz_e L (k + 2) _ (by push_cast; ring),
        cz_e L (k + 1) ((k : ℤ) + 2 - 1) (by push_cast; ring),
        cz_e L k ((k : ℤ) + 2 - 2) (by push_cast; ring), cB]

lemma zA (L : ℕ) (j : ℤ) : j * cz L j + (j - 1) * cz L (j - 1) + (j - 2) * cz L (j - 2)
    = (L : ℤ) * cz L (j - 1) + 2 * (L : ℤ) * cz L (j - 2) := by
  rcases lt_or_ge j 0 with h | h
  · rw [cz_neg _ _ h, cz_neg _ _ (by omega), cz_neg _ _ (by omega)]
    ring
  · obtain rfl | rfl | h2 : j = 0 ∨ j = 1 ∨ 2 ≤ j := by omega
    · have z1 : cz L ((0 : ℤ) - 1) = 0 := cz_neg _ _ (by norm_num)
      have z2 : cz L ((0 : ℤ) - 2) = 0 := cz_neg _ _ (by norm_num)
      rw [z1, z2]
      ring
    · have z2 : cz L ((1 : ℤ) - 2) = 0 := cz_neg _ _ (by norm_num)
      have e : cz L ((1 : ℤ) - 1) = c L 0 := cz_e L 0 _ (by norm_num)
      rw [z2, e, cz_e1, cA0]
      ring
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = (k : ℤ) + 2 := ⟨(j - 2).toNat, by omega⟩
      rw [cz_e L (k + 2) _ (by push_cast; ring),
        cz_e L (k + 1) ((k : ℤ) + 2 - 1) (by push_cast; ring),
        cz_e L k ((k : ℤ) + 2 - 2) (by push_cast; ring)]
      have h := cA L k
      linear_combination h

lemma zB' (L L' : ℕ) (j j1 j2 : ℤ) (hL : L' = L + 1) (h1 : j1 = j - 1) (h2 : j2 = j - 2) :
    cz L' j = cz L j + cz L j1 + cz L j2 := by
  subst hL h1 h2
  exact zB L j

lemma zA' (L : ℕ) (Lz j j1 j2 : ℤ) (hL : Lz = L) (h1 : j1 = j - 1) (h2 : j2 = j - 2) :
    j * cz L j + j1 * cz L j1 + j2 * cz L j2 = Lz * cz L j1 + 2 * Lz * cz L j2 := by
  subst hL h1 h2
  exact zA L j

lemma Q_succ (Q : ℤ[X]) (k : ℕ) : (Q * (1 + X + X ^ 2)).coeff k
    = Q.coeff k + (if 1 ≤ k then Q.coeff (k - 1) else 0) + (if 2 ≤ k then Q.coeff (k - 2) else 0) := by
  rw [mul_add, mul_add, mul_one, coeff_add, coeff_add]
  rcases k with _ | _ | k
  · simp [coeff_mul_X_pow']
  · have h1 : coeff (Q * X) (0 + 1) = coeff Q 0 := coeff_mul_X Q 0
    simp [coeff_mul_X_pow', h1]
  · have h1 : coeff (Q * X) (k + 1 + 1) = coeff Q (k + 1) := coeff_mul_X Q (k + 1)
    have h2 : coeff (Q * X ^ 2) (k + 1 + 1) = coeff Q k := coeff_mul_X_pow Q 2 k
    rw [h1, h2]
    simp

/-- the array of the statement as coefficients of (1 + X^2) (1 + X + X^2)^m -/
lemma T_poly (m k : ℕ) : T (m + 1) k = ((1 + X ^ 2) * (1 + X + X ^ 2 : ℤ[X]) ^ m).coeff k := by
  induction m generalizing k with
  | zero =>
    rw [pow_zero, mul_one, coeff_add, coeff_one, coeff_X_pow]
    rcases k with _ | _ | _ | k
    · simp [T]
    · simp [T]
    · simp [T]
    · have e4 : ¬ (k + 1 + 1 + 1 = 0 ∨ k + 1 + 1 + 1 = 2) := by omega
      simp only [T, if_neg e4]
      rw [if_neg (by omega), if_neg (by omega)]
      ring
  | succ m ih =>
    have hT : T (m + 1 + 1) k = T (m + 1) k + (if 1 ≤ k then T (m + 1) (k - 1) else 0)
        + (if 2 ≤ k then T (m + 1) (k - 2) else 0) := by rw [T]
    rw [hT, pow_succ (1 + X + X ^ 2 : ℤ[X]) m, ← mul_assoc, Q_succ]
    simp only [ih]

lemma T_eq (m k : ℕ) : T (m + 1) k = cz (m + 1) k - cz m ((k : ℤ) - 1) := by
  rw [T_poly, show (1 + X ^ 2) * (1 + X + X ^ 2 : ℤ[X]) ^ m
      = (1 + X + X ^ 2 : ℤ[X]) ^ (m + 1) - X * (1 + X + X ^ 2 : ℤ[X]) ^ m by ring, coeff_sub, cz_nat]
  rcases k with _ | k
  · rw [coeff_X_mul_zero, cz_neg _ _ (by norm_num)]
    rfl
  · rw [coeff_X_mul, cz_e m k _ (by push_cast; ring)]
    rfl

lemma T_eq' (m k L : ℕ) (j j1 : ℤ) (hL : L = m + 1) (hj : j = k) (hj1 : j1 = (k : ℤ) - 1) :
    T L k = cz L j - cz m j1 := by
  subst hL hj hj1
  exact T_eq m k

end OMA.P

set_option maxRecDepth 8000 in
open OMA.P in
theorem OMA.solution : type_of% @OMA.S_oeis_a025184.main := by
  intro n hn
  rcases Nat.lt_or_ge n 5 with hlt | hge
  · have hc : n = 4 := by omega
    rcases hc with rfl
    -- n = 4
    have v0 : a 4 = 189 := by decide
    have v1 : a 3 = 35 := by decide
    have v2 : a 2 = 7 := by decide
    have v3 : a 1 = 1 := by decide
    have v4 : a 0 = 1 := by decide
    rw [show (4 : ℕ) - 1 = 3 from rfl, show (4 : ℕ) - 2 = 2 from rfl, show (4 : ℕ) - 3 = 1 from rfl, show (4 : ℕ) - 4 = 0 from rfl, v0, v1, v2, v3, v4]
    norm_num
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 5 := ⟨n - 5, by omega⟩
  have t1 : M + 5 - 1 = M + 4 := by omega
  have t2 : M + 5 - 2 = M + 3 := by omega
  have t3 : M + 5 - 3 = M + 2 := by omega
  have t4 : M + 5 - 4 = M + 1 := by omega
  simp only [t1, t2, t3, t4]
  have a0 : a (M + 5) = cz (2 * M + 10) ((M : ℤ) + 5) - cz (2 * M + 9) ((M : ℤ) + 4) := by
    show T (2 * (M + 5)) (M + 5 - 0) = _
    exact T_eq' (2 * M + 9) (M + 5 - 0) (2 * (M + 5)) _ _ (by omega) (by omega) (by omega)
  have a1 : a (M + 4) = cz (2 * M + 8) ((M : ℤ) + 4) - cz (2 * M + 7) ((M : ℤ) + 3) := by
    show T (2 * (M + 4)) (M + 4 - 0) = _
    exact T_eq' (2 * M + 7) (M + 4 - 0) (2 * (M + 4)) _ _ (by omega) (by omega) (by omega)
  have a2 : a (M + 3) = cz (2 * M + 6) ((M : ℤ) + 3) - cz (2 * M + 5) ((M : ℤ) + 2) := by
    show T (2 * (M + 3)) (M + 3 - 0) = _
    exact T_eq' (2 * M + 5) (M + 3 - 0) (2 * (M + 3)) _ _ (by omega) (by omega) (by omega)
  have a3 : a (M + 2) = cz (2 * M + 4) ((M : ℤ) + 2) - cz (2 * M + 3) ((M : ℤ) + 1) := by
    show T (2 * (M + 2)) (M + 2 - 0) = _
    exact T_eq' (2 * M + 3) (M + 2 - 0) (2 * (M + 2)) _ _ (by omega) (by omega) (by omega)
  have a4 : a (M + 1) = cz (2 * M + 2) ((M : ℤ) + 1) - cz (2 * M + 1) ((M : ℤ)) := by
    show T (2 * (M + 1)) (M + 1 - 0) = _
    exact T_eq' (2 * M + 1) (M + 1 - 0) (2 * (M + 1)) _ _ (by omega) (by omega) (by omega)
  rw [a0, a1, a2, a3, a4]
  have i0 := zB' (2 * M + 9) (2 * M + 10) ((M : ℤ) + 5) ((M : ℤ) + 4) ((M : ℤ) + 3) (by omega) (by ring) (by ring)
  have i1 := zB' (2 * M + 8) (2 * M + 9) ((M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) (by omega) (by ring) (by ring)
  have i2 := zB' (2 * M + 8) (2 * M + 9) ((M : ℤ) + 5) ((M : ℤ) + 4) ((M : ℤ) + 3) (by omega) (by ring) (by ring)
  have i3 := zA' (2 * M + 9) (2 * (M : ℤ) + 9) ((M : ℤ) + 5) ((M : ℤ) + 4) ((M : ℤ) + 3) (by push_cast; ring) (by ring) (by ring)
  have i4 := zB' (2 * M + 7) (2 * M + 8) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (by omega) (by ring) (by ring)
  have i5 := zB' (2 * M + 7) (2 * M + 8) ((M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) (by omega) (by ring) (by ring)
  have i6 := zA' (2 * M + 8) (2 * (M : ℤ) + 8) ((M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) (by push_cast; ring) (by ring) (by ring)
  have i7 := zA' (2 * M + 8) (2 * (M : ℤ) + 8) ((M : ℤ) + 5) ((M : ℤ) + 4) ((M : ℤ) + 3) (by push_cast; ring) (by ring) (by ring)
  have i8 := zB' (2 * M + 6) (2 * M + 7) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (by omega) (by ring) (by ring)
  have i9 := zA' (2 * M + 7) (2 * (M : ℤ) + 7) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (by push_cast; ring) (by ring) (by ring)
  have i10 := zB' (2 * M + 6) (2 * M + 7) ((M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) (by omega) (by ring) (by ring)
  have i11 := zA' (2 * M + 7) (2 * (M : ℤ) + 7) ((M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) (by push_cast; ring) (by ring) (by ring)
  have i12 := zB' (2 * M + 5) (2 * M + 6) ((M : ℤ) + 2) ((M : ℤ) + 1) ((M : ℤ)) (by omega) (by ring) (by ring)
  have i13 := zB' (2 * M + 5) (2 * M + 6) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (by omega) (by ring) (by ring)
  have i14 := zA' (2 * M + 6) (2 * (M : ℤ) + 6) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (by push_cast; ring) (by ring) (by ring)
  have i15 := zA' (2 * M + 6) (2 * (M : ℤ) + 6) ((M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) (by push_cast; ring) (by ring) (by ring)
  have i16 := zB' (2 * M + 4) (2 * M + 5) ((M : ℤ) + 2) ((M : ℤ) + 1) ((M : ℤ)) (by omega) (by ring) (by ring)
  have i17 := zA' (2 * M + 5) (2 * (M : ℤ) + 5) ((M : ℤ) + 2) ((M : ℤ) + 1) ((M : ℤ)) (by push_cast; ring) (by ring) (by ring)
  have i18 := zB' (2 * M + 4) (2 * M + 5) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (by omega) (by ring) (by ring)
  have i19 := zA' (2 * M + 5) (2 * (M : ℤ) + 5) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (by push_cast; ring) (by ring) (by ring)
  have i20 := zB' (2 * M + 3) (2 * M + 4) ((M : ℤ) + 1) ((M : ℤ)) ((M : ℤ) - 1) (by omega) (by ring) (by ring)
  have i21 := zB' (2 * M + 3) (2 * M + 4) ((M : ℤ) + 2) ((M : ℤ) + 1) ((M : ℤ)) (by omega) (by ring) (by ring)
  have i22 := zA' (2 * M + 4) (2 * (M : ℤ) + 4) ((M : ℤ) + 2) ((M : ℤ) + 1) ((M : ℤ)) (by push_cast; ring) (by ring) (by ring)
  have i23 := zA' (2 * M + 4) (2 * (M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (by push_cast; ring) (by ring) (by ring)
  have i24 := zB' (2 * M + 2) (2 * M + 3) ((M : ℤ) + 1) ((M : ℤ)) ((M : ℤ) - 1) (by omega) (by ring) (by ring)
  have i25 := zA' (2 * M + 3) (2 * (M : ℤ) + 3) ((M : ℤ) + 1) ((M : ℤ)) ((M : ℤ) - 1) (by push_cast; ring) (by ring) (by ring)
  have i26 := zB' (2 * M + 2) (2 * M + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) ((M : ℤ)) (by omega) (by ring) (by ring)
  have i27 := zA' (2 * M + 3) (2 * (M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) ((M : ℤ)) (by push_cast; ring) (by ring) (by ring)
  have i28 := zB' (2 * M + 1) (2 * M + 2) ((M : ℤ)) ((M : ℤ) - 1) ((M : ℤ) - 2) (by omega) (by ring) (by ring)
  have i29 := zB' (2 * M + 1) (2 * M + 2) ((M : ℤ) + 1) ((M : ℤ)) ((M : ℤ) - 1) (by omega) (by ring) (by ring)
  have i30 := zA' (2 * M + 2) (2 * (M : ℤ) + 2) ((M : ℤ) + 1) ((M : ℤ)) ((M : ℤ) - 1) (by push_cast; ring) (by ring) (by ring)
  have i31 := zA' (2 * M + 2) (2 * (M : ℤ) + 2) ((M : ℤ) + 2) ((M : ℤ) + 1) ((M : ℤ)) (by push_cast; ring) (by ring) (by ring)
  have i32 := zA' (2 * M + 1) (2 * (M : ℤ) + 1) ((M : ℤ)) ((M : ℤ) - 1) ((M : ℤ) - 2) (by push_cast; ring) (by ring) (by ring)
  have i33 := zA' (2 * M + 1) (2 * (M : ℤ) + 1) ((M : ℤ) + 1) ((M : ℤ)) ((M : ℤ) - 1) (by push_cast; ring) (by ring) (by ring)
  push_cast
  linear_combination (30030 + 19371 * (M : ℤ) + 4158 * (M : ℤ) ^ 2 + 297 * (M : ℤ) ^ 3) * i0 + (-10010 - 6457 * (M : ℤ) - 1386 * (M : ℤ) ^ 2 - 99 * (M : ℤ) ^ 3) * i1 + (40040 + 25828 * (M : ℤ) + 5544 * (M : ℤ) ^ 2 + 396 * (M : ℤ) ^ 3) * i2 + (-2002 - 891 * (M : ℤ) - 99 * (M : ℤ) ^ 2) * i3 + (137709 + 91982 * (M : ℤ) + 20471 * (M : ℤ) ^ 2 + 1518 * (M : ℤ) ^ 3) * i4 + (776292 + 737825 * (M : ℤ) + 228646 * (M : ℤ) ^ 2 + 23177 * (M : ℤ) ^ 3) * i5 + (715 + 308 * (M : ℤ) + 33 * (M : ℤ) ^ 2) * i6 + (8008 + 3564 * (M : ℤ) + 396 * (M : ℤ) ^ 2) * i7 + (-58322 - 109197 * (M : ℤ) - 45166 * (M : ℤ) ^ 2 - 5379 * (M : ℤ) ^ 3) * i8 + (-10593 - 4631 * (M : ℤ) - 506 * (M : ℤ) ^ 2) * i9 + (1063304 + 1003178 * (M : ℤ) + 309298 * (M : ℤ) ^ 2 + 31240 * (M : ℤ) ^ 3) * i10 + (-71753 - 48400 * (M : ℤ) - 8063 * (M : ℤ) ^ 2) * i11 + (3684450 + 3574065 * (M : ℤ) + 1145199 * (M : ℤ) ^ 2 + 121374 * (M : ℤ) ^ 3) * i12 + (-1783908 - 1206609 * (M : ℤ) - 156786 * (M : ℤ) ^ 2 + 15735 * (M : ℤ) ^ 3) * i13 + (5302 + 8481 * (M : ℤ) + 1793 * (M : ℤ) ^ 2) * i14 + (265826 + 184338 * (M : ℤ) + 31240 * (M : ℤ) ^ 2) * i15 + (6065640 + 5781159 * (M : ℤ) + 1808082 * (M : ℤ) ^ 2 + 184923 * (M : ℤ) ^ 3) * i16 + (-368445 - 246873 * (M : ℤ) - 40458 * (M : ℤ) ^ 2) * i17 + (-1641654 - 869436 * (M : ℤ) + 36450 * (M : ℤ) ^ 2 + 47952 * (M : ℤ) ^ 3) * i18 + (-47418 - 96585 * (M : ℤ) - 32217 * (M : ℤ) ^ 2) * i19 + (-1681155 + 445068 * (M : ℤ) + 1234737 * (M : ℤ) ^ 2 + 315090 * (M : ℤ) ^ 3) * i20 + (-868320 - 1959768 * (M : ℤ) - 1234116 * (M : ℤ) ^ 2 - 235656 * (M : ℤ) ^ 3) * i21 + (-758205 - 438318 * (M : ℤ) - 61641 * (M : ℤ) ^ 2) * i22 + (-547218 - 107406 * (M : ℤ) + 47952 * (M : ℤ) ^ 2) * i23 + (3534300 + 6747300 * (M : ℤ) + 4061232 * (M : ℤ) ^ 2 + 771120 * (M : ℤ) ^ 3) * i24 + (240165 - 166509 * (M : ℤ) - 105030 * (M : ℤ) ^ 2) * i25 + (-1477980 - 2551122 * (M : ℤ) - 1394442 * (M : ℤ) ^ 2 - 244188 * (M : ℤ) ^ 3) * i26 + (304830 + 143262 * (M : ℤ) + 8532 * (M : ℤ) ^ 2) * i27 + (-2313360 - 4202604 * (M : ℤ) - 2467584 * (M : ℤ) ^ 2 - 462672 * (M : ℤ) ^ 3) * i28 + (289170 + 597618 * (M : ℤ) + 385560 * (M : ℤ) ^ 2 + 77112 * (M : ℤ) ^ 3) * i29 + (-706860 - 925344 * (M : ℤ) - 257040 * (M : ℤ) ^ 2) * i30 + (-738990 - 906066 * (M : ℤ) - 244188 * (M : ℤ) ^ 2) * i31 + (578340 + 616896 * (M : ℤ) + 154224 * (M : ℤ) ^ 2) * i32 + (289170 + 308448 * (M : ℤ) + 77112 * (M : ℤ) ^ 2) * i33
