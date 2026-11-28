import OMAStatements.S_oeis_a025183
import Mathlib

open OMA.S_oeis_a025183 Polynomial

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
theorem OMA.solution : type_of% @OMA.S_oeis_a025183.main := by
  intro n hn
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 4 := ⟨n - 4, by omega⟩
  have t1 : M + 4 - 1 = M + 3 := by omega
  have t2 : M + 4 - 2 = M + 2 := by omega
  have t3 : M + 4 - 3 = M + 1 := by omega
  simp only [t1, t2, t3]
  have a0 : a (M + 4) = cz (2 * M + 7) ((M : ℤ) + 4) - cz (2 * M + 6) ((M : ℤ) + 3) := by
    show T (2 * (M + 4) - 1) (M + 4) = _
    exact T_eq' (2 * M + 6) (M + 4) (2 * (M + 4) - 1) _ _ (by omega) (by omega) (by omega)
  have a1 : a (M + 3) = cz (2 * M + 5) ((M : ℤ) + 3) - cz (2 * M + 4) ((M : ℤ) + 2) := by
    show T (2 * (M + 3) - 1) (M + 3) = _
    exact T_eq' (2 * M + 4) (M + 3) (2 * (M + 3) - 1) _ _ (by omega) (by omega) (by omega)
  have a2 : a (M + 2) = cz (2 * M + 3) ((M : ℤ) + 2) - cz (2 * M + 2) ((M : ℤ) + 1) := by
    show T (2 * (M + 2) - 1) (M + 2) = _
    exact T_eq' (2 * M + 2) (M + 2) (2 * (M + 2) - 1) _ _ (by omega) (by omega) (by omega)
  have a3 : a (M + 1) = cz (2 * M + 1) ((M : ℤ) + 1) - cz (2 * M + 0) ((M : ℤ)) := by
    show T (2 * (M + 1) - 1) (M + 1) = _
    exact T_eq' (2 * M + 0) (M + 1) (2 * (M + 1) - 1) _ _ (by omega) (by omega) (by omega)
  rw [a0, a1, a2, a3]
  have i0 := zB' (2 * M + 6) (2 * M + 7) ((M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) (by omega) (by ring) (by ring)
  have i1 := zB' (2 * M + 5) (2 * M + 6) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (by omega) (by ring) (by ring)
  have i2 := zB' (2 * M + 5) (2 * M + 6) ((M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) (by omega) (by ring) (by ring)
  have i3 := zA' (2 * M + 6) (2 * (M : ℤ) + 6) ((M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) (by push_cast; ring) (by ring) (by ring)
  have i4 := zB' (2 * M + 4) (2 * M + 5) ((M : ℤ) + 2) ((M : ℤ) + 1) ((M : ℤ)) (by omega) (by ring) (by ring)
  have i5 := zB' (2 * M + 4) (2 * M + 5) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (by omega) (by ring) (by ring)
  have i6 := zA' (2 * M + 5) (2 * (M : ℤ) + 5) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (by push_cast; ring) (by ring) (by ring)
  have i7 := zA' (2 * M + 5) (2 * (M : ℤ) + 5) ((M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) (by push_cast; ring) (by ring) (by ring)
  have i8 := zB' (2 * M + 3) (2 * M + 4) ((M : ℤ) + 2) ((M : ℤ) + 1) ((M : ℤ)) (by omega) (by ring) (by ring)
  have i9 := zA' (2 * M + 4) (2 * (M : ℤ) + 4) ((M : ℤ) + 2) ((M : ℤ) + 1) ((M : ℤ)) (by push_cast; ring) (by ring) (by ring)
  have i10 := zB' (2 * M + 3) (2 * M + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (by omega) (by ring) (by ring)
  have i11 := zA' (2 * M + 4) (2 * (M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (by push_cast; ring) (by ring) (by ring)
  have i12 := zB' (2 * M + 2) (2 * M + 3) ((M : ℤ) + 1) ((M : ℤ)) ((M : ℤ) - 1) (by omega) (by ring) (by ring)
  have i13 := zB' (2 * M + 2) (2 * M + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) ((M : ℤ)) (by omega) (by ring) (by ring)
  have i14 := zA' (2 * M + 3) (2 * (M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) ((M : ℤ)) (by push_cast; ring) (by ring) (by ring)
  have i15 := zA' (2 * M + 3) (2 * (M : ℤ) + 3) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (by push_cast; ring) (by ring) (by ring)
  have i16 := zB' (2 * M + 1) (2 * M + 2) ((M : ℤ) + 1) ((M : ℤ)) ((M : ℤ) - 1) (by omega) (by ring) (by ring)
  have i17 := zA' (2 * M + 2) (2 * (M : ℤ) + 2) ((M : ℤ) + 1) ((M : ℤ)) ((M : ℤ) - 1) (by push_cast; ring) (by ring) (by ring)
  have i18 := zB' (2 * M + 1) (2 * M + 2) ((M : ℤ) + 2) ((M : ℤ) + 1) ((M : ℤ)) (by omega) (by ring) (by ring)
  have i19 := zA' (2 * M + 2) (2 * (M : ℤ) + 2) ((M : ℤ) + 2) ((M : ℤ) + 1) ((M : ℤ)) (by push_cast; ring) (by ring) (by ring)
  have i20 := zB' (2 * M + 0) (2 * M + 1) ((M : ℤ)) ((M : ℤ) - 1) ((M : ℤ) - 2) (by omega) (by ring) (by ring)
  have i21 := zB' (2 * M + 0) (2 * M + 1) ((M : ℤ) + 1) ((M : ℤ)) ((M : ℤ) - 1) (by omega) (by ring) (by ring)
  have i22 := zA' (2 * M + 1) (2 * (M : ℤ) + 1) ((M : ℤ) + 1) ((M : ℤ)) ((M : ℤ) - 1) (by push_cast; ring) (by ring) (by ring)
  have i23 := zA' (2 * M + 1) (2 * (M : ℤ) + 1) ((M : ℤ) + 2) ((M : ℤ) + 1) ((M : ℤ)) (by push_cast; ring) (by ring) (by ring)
  have i24 := zA' (2 * M + 0) (2 * (M : ℤ) + 0) ((M : ℤ)) ((M : ℤ) - 1) ((M : ℤ) - 2) (by push_cast; ring) (by ring) (by ring)
  have i25 := zA' (2 * M + 0) (2 * (M : ℤ) + 0) ((M : ℤ) + 1) ((M : ℤ)) ((M : ℤ) - 1) (by push_cast; ring) (by ring) (by ring)
  push_cast
  have hden : (2 + (M : ℤ) : ℤ) ≠ 0 := by positivity
  refine (mul_eq_zero.mp (?_ : (2 + (M : ℤ) : ℤ) * _ = 0)).resolve_left hden
  linear_combination (95345280 + 198265104 * (M : ℤ) + 159830316 * (M : ℤ) ^ 2 + 62498088 * (M : ℤ) ^ 3 + 11870469 * (M : ℤ) ^ 4 + 877473 * (M : ℤ) ^ 5) * i0 + (-28603584 - 60432984 * (M : ℤ) - 49645710 * (M : ℤ) ^ 2 - 19838745 * (M : ℤ) ^ 3 - 3859326 * (M : ℤ) ^ 4 - 292491 * (M : ℤ) ^ 5) * i1 + (133483392 + 275664240 * (M : ℤ) + 220369212 * (M : ℤ) ^ 2 + 85318686 * (M : ℤ) ^ 3 + 16022286 * (M : ℤ) ^ 4 + 1169964 * (M : ℤ) ^ 5) * i2 + (-9534528 - 16966152 * (M : ℤ) - 10893186 * (M : ℤ) ^ 2 - 2981853 * (M : ℤ) ^ 3 - 292491 * (M : ℤ) ^ 4) * i3 + (381381120 + 820074912 * (M : ℤ) + 688583844 * (M : ℤ) ^ 2 + 282679194 * (M : ℤ) ^ 3 + 56836404 * (M : ℤ) ^ 4 + 4484862 * (M : ℤ) ^ 5) * i4 + (-278701344 - 535051872 * (M : ℤ) - 381050178 * (M : ℤ) ^ 2 - 120817773 * (M : ℤ) ^ 3 - 15207654 * (M : ℤ) ^ 4 - 299331 * (M : ℤ) ^ 5) * i5 + (3178176 + 5655384 * (M : ℤ) + 3631062 * (M : ℤ) ^ 2 + 993951 * (M : ℤ) ^ 3 + 97497 * (M : ℤ) ^ 4) * i6 + (33370848 + 60573348 * (M : ℤ) + 39948966 * (M : ℤ) ^ 2 + 11342430 * (M : ℤ) ^ 3 + 1169964 * (M : ℤ) ^ 4) * i7 + (650338560 + 1392166920 * (M : ℤ) + 1159406412 * (M : ℤ) ^ 2 + 469318362 * (M : ℤ) ^ 3 + 92248077 * (M : ℤ) ^ 4 + 7032897 * (M : ℤ) ^ 5) * i8 + (-47672640 - 84632124 * (M : ℤ) - 54335934 * (M : ℤ) ^ 2 - 14958924 * (M : ℤ) ^ 3 - 1494954 * (M : ℤ) ^ 4) * i9 + (-295989120 - 540496548 * (M : ℤ) - 355411710 * (M : ℤ) ^ 2 - 96399990 * (M : ℤ) ^ 3 - 7214760 * (M : ℤ) ^ 4 + 597528 * (M : ℤ) ^ 5) * i10 + (5762592 - 105972 * (M : ℤ) - 8510832 * (M : ℤ) ^ 2 - 5302317 * (M : ℤ) ^ 3 - 896859 * (M : ℤ) ^ 4) * i11 + (-355745280 - 644763568 * (M : ℤ) - 371197400 * (M : ℤ) ^ 2 - 36691676 * (M : ℤ) ^ 3 + 30249566 * (M : ℤ) ^ 4 + 7078710 * (M : ℤ) ^ 5) * i12 + (30576000 - 29765456 * (M : ℤ) - 141913560 * (M : ℤ) ^ 2 - 128447804 * (M : ℤ) ^ 3 - 46450362 * (M : ℤ) ^ 4 - 6036584 * (M : ℤ) ^ 5) * i13 + (-108389760 - 177832940 * (M : ℤ) - 104317932 * (M : ℤ) ^ 2 - 26060761 * (M : ℤ) ^ 3 - 2344299 * (M : ℤ) ^ 4) * i14 + (-98663040 - 147277836 * (M : ℤ) - 69377958 * (M : ℤ) ^ 2 - 9007344 * (M : ℤ) ^ 3 + 597528 * (M : ℤ) ^ 4) * i15 + (91289376 + 386752032 * (M : ℤ) + 607692936 * (M : ℤ) ^ 2 + 446790288 * (M : ℤ) ^ 3 + 155009688 * (M : ℤ) ^ 4 + 20449680 * (M : ℤ) ^ 5) * i16 + (71149056 + 86263280 * (M : ℤ) + 22481512 * (M : ℤ) ^ 2 - 6150572 * (M : ℤ) ^ 3 - 2359570 * (M : ℤ) ^ 4) * i17 + (-60859584 - 222333264 * (M : ℤ) - 296143384 * (M : ℤ) ^ 2 - 185726156 * (M : ℤ) ^ 3 - 55766630 * (M : ℤ) ^ 4 - 6475732 * (M : ℤ) ^ 5) * i18 + (45717792 + 73425008 * (M : ℤ) + 40402408 * (M : ℤ) ^ 2 + 8437972 * (M : ℤ) ^ 3 + 439148 * (M : ℤ) ^ 4) * i19 + (-60859584 - 247691424 * (M : ℤ) - 379061616 * (M : ℤ) ^ 2 - 273783768 * (M : ℤ) ^ 3 - 93823800 * (M : ℤ) ^ 4 - 12269808 * (M : ℤ) ^ 5) * i20 + (15214896 + 54315408 * (M : ℤ) + 75215148 * (M : ℤ) ^ 2 + 50388624 * (M : ℤ) ^ 3 + 16318956 * (M : ℤ) ^ 4 + 2044968 * (M : ℤ) ^ 5) * i21 + (-30429792 - 98487552 * (M : ℤ) - 104076760 * (M : ℤ) ^ 2 - 44853336 * (M : ℤ) ^ 3 - 6816560 * (M : ℤ) ^ 4) * i22 + (-30429792 - 95951736 * (M : ℤ) - 100095824 * (M : ℤ) ^ 2 - 42815166 * (M : ℤ) ^ 3 - 6475732 * (M : ℤ) ^ 4) * i23 + (30429792 + 78201024 * (M : ℤ) + 72229272 * (M : ℤ) ^ 2 + 28547976 * (M : ℤ) ^ 3 + 4089936 * (M : ℤ) ^ 4) * i24 + (15214896 + 39100512 * (M : ℤ) + 36114636 * (M : ℤ) ^ 2 + 14273988 * (M : ℤ) ^ 3 + 2044968 * (M : ℤ) ^ 4) * i25
