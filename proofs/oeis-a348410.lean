import OMAStatements.S_oeis_a348410
import Mathlib

open OMA.S_oeis_a348410 PowerSeries

namespace OMA.P

/-- the inverse of (1 - X)(1 - X^2) -/
noncomputable def q : ℚ⟦X⟧ := ((1 - X) * (1 - X ^ 2) : ℚ⟦X⟧)⁻¹

lemma pq : (1 - X - X ^ 2 + X ^ 3 : ℚ⟦X⟧) * q = 1 := by
  have h : ((1 - X) * (1 - X ^ 2) : ℚ⟦X⟧) * q = 1 := by
    unfold q
    apply PowerSeries.mul_inv_cancel
    simp
  linear_combination h

/-- coefficients of the powers of q -/
noncomputable def c (m j : ℕ) : ℚ := coeff j (q ^ m)

lemma cBk (m k : ℕ) : c m k = c (m + 1) k - (if 1 ≤ k then c (m + 1) (k - 1) else 0)
    - (if 2 ≤ k then c (m + 1) (k - 2) else 0) + (if 3 ≤ k then c (m + 1) (k - 3) else 0) := by
  unfold c
  have e : q ^ m = q ^ (m + 1) - q ^ (m + 1) * X ^ 1 - q ^ (m + 1) * X ^ 2 + q ^ (m + 1) * X ^ 3 := by
    rw [pow_succ]
    linear_combination (-(q ^ m)) * pq
  conv_lhs => rw [e]
  simp only [map_sub, map_add, coeff_mul_X_pow']

lemma dOfNat (m : ℕ) [m.AtLeastTwo] : derivative ℚ (ofNat(m) : PowerSeries ℚ) = 0 := by
  rw [← Nat.cast_ofNat (R := PowerSeries ℚ)]
  exact Derivation.map_natCast _ _

lemma dq : derivative ℚ q = (1 + 2 * X - 3 * X ^ 2) * q ^ 2 := by
  have h := congrArg (derivative ℚ) pq
  simp only [map_sub, map_add, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul, nsmul_eq_mul,
    Derivation.map_one_eq_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, zero_sub] at h
  linear_combination (-(derivative ℚ q)) * pq + q * h

lemma dqm (m : ℕ) : derivative ℚ (q ^ m) = C (m : ℚ) * ((1 + 2 * X - 3 * X ^ 2) * q ^ (m + 1)) := by
  rcases m with _ | k
  · simp
  · rw [Derivation.leibniz_pow, dq]
    simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
    rw [← map_natCast (C (R := ℚ)) (k + 1)]
    ring

lemma cAk (m k : ℕ) : ((k : ℚ) + 1) * c m (k + 1)
    = (m : ℚ) * (c (m + 1) k + 2 * (if 1 ≤ k then c (m + 1) (k - 1) else 0)
      - 3 * (if 2 ≤ k then c (m + 1) (k - 2) else 0)) := by
  have h := congrArg (coeff k) (dqm m)
  have e : (1 + 2 * X - 3 * X ^ 2) * q ^ (m + 1)
      = q ^ (m + 1) + C (2 : ℚ) * (q ^ (m + 1) * X ^ 1) - C (3 : ℚ) * (q ^ (m + 1) * X ^ 2) := by
    simp only [map_ofNat]
    ring
  rw [coeff_derivative, e, coeff_C_mul, map_sub, map_add, coeff_C_mul, coeff_C_mul, coeff_mul_X_pow',
    coeff_mul_X_pow'] at h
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

lemma zB (L : ℕ) (j : ℤ) :
    cz L j = cz (L + 1) j - cz (L + 1) (j - 1) - cz (L + 1) (j - 2) + cz (L + 1) (j - 3) := by
  rcases lt_or_ge j 0 with h | h
  · rw [cz_neg L j h, cz_neg (L + 1) j h, cz_neg (L + 1) (j - 1) (by omega), cz_neg (L + 1) (j - 2) (by omega),
      cz_neg (L + 1) (j - 3) (by omega)]
    ring
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [cz_nat, cz_nat, cz_shift (L + 1) k 1 ((k : ℤ) - 1) (by push_cast; ring),
      cz_shift (L + 1) k 2 ((k : ℤ) - 2) (by push_cast; ring), cz_shift (L + 1) k 3 ((k : ℤ) - 3) (by push_cast; ring)]
    exact cBk L k

lemma zA (L : ℕ) (j : ℤ) : ((j : ℚ) + 1) * cz L (j + 1)
    = (L : ℚ) * (cz (L + 1) j + 2 * cz (L + 1) (j - 1) - 3 * cz (L + 1) (j - 2)) := by
  rcases lt_or_ge j 0 with h | h
  · rcases eq_or_lt_of_le (show j + 1 ≤ 0 by omega) with h1 | h1
    · have h2 : ((j : ℚ) + 1) = 0 := by exact_mod_cast h1
      rw [cz_neg (L + 1) j h, cz_neg (L + 1) (j - 1) (by omega), cz_neg (L + 1) (j - 2) (by omega), h2]
      ring
    · rw [cz_neg L (j + 1) h1, cz_neg (L + 1) j h, cz_neg (L + 1) (j - 1) (by omega),
        cz_neg (L + 1) (j - 2) (by omega)]
      ring
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [cz_e L (k + 1) ((k : ℤ) + 1) (by push_cast; ring), cz_nat,
      cz_shift (L + 1) k 1 ((k : ℤ) - 1) (by push_cast; ring), cz_shift (L + 1) k 2 ((k : ℤ) - 2) (by push_cast; ring)]
    have h3 := cAk L k
    push_cast
    linear_combination h3

lemma zB' (L L' : ℕ) (j j1 j2 j3 : ℤ) (hL : L' = L + 1) (h1 : j1 = j - 1) (h2 : j2 = j - 2) (h3 : j3 = j - 3) :
    cz L j = cz L' j - cz L' j1 - cz L' j2 + cz L' j3 := by
  subst hL h1 h2 h3
  exact zB L j

lemma zA' (L L' : ℕ) (Lq jq : ℚ) (j j0 j1 j2 : ℤ) (hL : L' = L + 1) (hLq : Lq = L) (hjq : jq = (j : ℚ) + 1)
    (h0 : j0 = j + 1) (h1 : j1 = j - 1) (h2 : j2 = j - 2) :
    jq * cz L j0 = Lq * (cz L' j + 2 * cz L' j1 - 3 * cz L' j2) := by
  subst hL hLq hjq h0 h1 h2
  exact zA L j

/-- u = 1/(1 - X) -/
noncomputable def u : ℚ⟦X⟧ := mk 1

lemma hu : u * (1 - X) = 1 := mk_one_mul_one_sub_eq_one ℚ

/-- 1/(1 - X^2) -/
noncomputable def E : ℚ⟦X⟧ := expand 2 (by norm_num) u

lemma hE : E * (1 - X ^ 2) = 1 := by
  have h := congrArg (expand 2 (by norm_num : (2 : ℕ) ≠ 0)) hu
  rw [map_mul, map_sub, map_one, expand_X] at h
  exact h

lemma q_eq : q = u * E := by
  have h0 : ((1 - X) * (1 - X ^ 2) : ℚ⟦X⟧) * q = 1 := by linear_combination pq
  linear_combination (-(q * E * (1 - X ^ 2))) * hu + (-q) * hE + (u * E) * h0

lemma even_sum (h : ℕ → ℚ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (if 2 ∣ k then h k else 0) = ∑ j ∈ Finset.range (n / 2 + 1), h (2 * j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hd : 2 ∣ n + 1
    · rw [if_pos hd, show (n + 1) / 2 + 1 = n / 2 + 1 + 1 by omega,
        Finset.sum_range_succ (fun j => h (2 * j)) (n / 2 + 1), show 2 * (n / 2 + 1) = n + 1 by omega]
    · rw [if_neg hd, show (n + 1) / 2 = n / 2 by omega]
      simp

lemma c_formula (d : ℕ) : c (d + 1) (d + 1)
    = ∑ j ∈ Finset.range ((d + 1) / 2 + 1), ((d + j).choose d : ℚ) * ((d + (d + 1 - 2 * j)).choose d : ℚ) := by
  unfold c
  have e : q ^ (d + 1) = expand 2 (by norm_num) (mk fun n => ((d + n).choose d : ℚ))
      * (mk fun n => ((d + n).choose d : ℚ)) := by
    rw [q_eq, mul_pow, ← mk_one_pow_eq_mk_choose_add]
    unfold E u
    rw [map_pow, mul_comm]
  rw [e, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_expand, coeff_mk]
  rw [show (d + 1).succ = d + 1 + 1 from rfl]
  have h2 : ∀ k ∈ Finset.range (d + 1 + 1),
      (if 2 ∣ k then ((d + k / 2).choose d : ℚ) else 0) * ((d + (d + 1 - k)).choose d : ℚ)
        = if 2 ∣ k then ((d + k / 2).choose d : ℚ) * ((d + (d + 1 - k)).choose d : ℚ) else 0 := by
    intro k _
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h2,
    even_sum (fun k => ((d + k / 2).choose d : ℚ) * ((d + (d + 1 - k)).choose d : ℚ)) (d + 1)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.mul_div_cancel_left j (by norm_num)]

lemma a_bridge (d : ℕ) : ((a (d + 1) : ℕ) : ℚ) = c (d + 1) (d + 1) := by
  rw [c_formula]
  unfold a
  push_cast
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : 2 * j ≤ d + 1 := by
    have := Finset.mem_range.mp hj
    omega
  have e1 : (2 * (d + 1) - 2 * j - 1).choose (d + 1 - 2 * j) = (d + (d + 1 - 2 * j)).choose d := by
    rw [show 2 * (d + 1) - 2 * j - 1 = d + (d + 1 - 2 * j) by omega]
    exact Nat.choose_symm_of_eq_add (by omega)
  have e2 : (d + 1 + j - 1).choose j = (d + j).choose d := by
    rw [show d + 1 + j - 1 = d + j by omega]
    exact Nat.choose_symm_of_eq_add (by omega)
  rw [e1, e2]
  ring

lemma a_eq' (d : ℕ) (j : ℤ) (hj : j = (d : ℤ) + 1) : ((a (d + 1) : ℕ) : ℚ) = cz (d + 1) j := by
  subst hj
  rw [a_bridge, cz_e (d + 1) (d + 1) _ (by push_cast; ring)]

end OMA.P

set_option maxRecDepth 8000 in
open OMA.P in
theorem OMA.solution : type_of% @OMA.S_oeis_a348410.main := by
  intro n hn
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 5 := ⟨n - 5, by omega⟩
  have t1 : M + 5 - 1 = M + 4 := by omega
  have t2 : M + 5 - 2 = M + 3 := by omega
  have t3 : M + 5 - 3 = M + 2 := by omega
  have t4 : M + 5 - 4 = M + 1 := by omega
  rw [t1, t2, t3, t4]
  have key : 7168 * ((M : ℚ) + 5) * (2 * ((M : ℚ) + 5) - 1) * (((M : ℚ) + 5) - 1) * ((a (M + 5) : ℕ) : ℚ) - 64 * (((M : ℚ) + 5) - 1) * (1759 * ((M : ℚ) + 5) ^ 2 - 5294 * ((M : ℚ) + 5) + 5112) * ((a (M + 4) : ℕ) : ℚ) + 12 * (7561 * ((M : ℚ) + 5) ^ 3 - 75690 * ((M : ℚ) + 5) ^ 2 + 165271 * ((M : ℚ) + 5) - 101070) * ((a (M + 3) : ℕ) : ℚ) + 5 * (110593 * ((M : ℚ) + 5) ^ 3 - 743946 * ((M : ℚ) + 5) ^ 2 + 1659971 * ((M : ℚ) + 5) - 1232778) * ((a (M + 2) : ℕ) : ℚ) + 2680 * (4 * ((M : ℚ) + 5) - 15) * (2 * ((M : ℚ) + 5) - 7) * (4 * ((M : ℚ) + 5) - 13) * ((a (M + 1) : ℕ) : ℚ) = 0 := by
    have a0 : ((a (M + 5) : ℕ) : ℚ) = cz (M + 5) ((M : ℤ) + 5) := a_eq' (M + 4) _ (by push_cast; ring)
    have a1 : ((a (M + 4) : ℕ) : ℚ) = cz (M + 4) ((M : ℤ) + 4) := a_eq' (M + 3) _ (by push_cast; ring)
    have a2 : ((a (M + 3) : ℕ) : ℚ) = cz (M + 3) ((M : ℤ) + 3) := a_eq' (M + 2) _ (by push_cast; ring)
    have a3 : ((a (M + 2) : ℕ) : ℚ) = cz (M + 2) ((M : ℤ) + 2) := a_eq' (M + 1) _ (by push_cast; ring)
    have a4 : ((a (M + 1) : ℕ) : ℚ) = cz (M + 1) ((M : ℤ) + 1) := a_eq' (M + 0) _ (by push_cast; ring)
    rw [a0, a1, a2, a3, a4]
    have i0 := zA' (M + 5) (M + 6) ((M : ℚ) + 5) ((M : ℚ) + 2) ((M : ℤ) + 1) ((M : ℤ) + 2) (M : ℤ) ((M : ℤ) - 1) (by omega) (by push_cast; ring) (by push_cast; ring) (by ring) (by ring) (by ring)
    have i1 := zB' (M + 5) (M + 6) ((M : ℤ) + 2) ((M : ℤ) + 1) (M : ℤ) ((M : ℤ) - 1) (by omega) (by ring) (by ring) (by ring)
    have i2 := zA' (M + 5) (M + 6) ((M : ℚ) + 5) ((M : ℚ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 3) ((M : ℤ) + 1) (M : ℤ) (by omega) (by push_cast; ring) (by push_cast; ring) (by ring) (by ring) (by ring)
    have i3 := zB' (M + 5) (M + 6) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (M : ℤ) (by omega) (by ring) (by ring) (by ring)
    have i4 := zA' (M + 5) (M + 6) ((M : ℚ) + 5) ((M : ℚ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 4) ((M : ℤ) + 2) ((M : ℤ) + 1) (by omega) (by push_cast; ring) (by push_cast; ring) (by ring) (by ring) (by ring)
    have i5 := zB' (M + 5) (M + 6) ((M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (by omega) (by ring) (by ring) (by ring)
    have i6 := zA' (M + 5) (M + 6) ((M : ℚ) + 5) ((M : ℚ) + 5) ((M : ℤ) + 4) ((M : ℤ) + 5) ((M : ℤ) + 3) ((M : ℤ) + 2) (by omega) (by push_cast; ring) (by push_cast; ring) (by ring) (by ring) (by ring)
    have i7 := zA' (M + 4) (M + 5) ((M : ℚ) + 4) ((M : ℚ) + 2) ((M : ℤ) + 1) ((M : ℤ) + 2) (M : ℤ) ((M : ℤ) - 1) (by omega) (by push_cast; ring) (by push_cast; ring) (by ring) (by ring) (by ring)
    have i8 := zB' (M + 4) (M + 5) ((M : ℤ) + 2) ((M : ℤ) + 1) (M : ℤ) ((M : ℤ) - 1) (by omega) (by ring) (by ring) (by ring)
    have i9 := zA' (M + 4) (M + 5) ((M : ℚ) + 4) ((M : ℚ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 3) ((M : ℤ) + 1) (M : ℤ) (by omega) (by push_cast; ring) (by push_cast; ring) (by ring) (by ring) (by ring)
    have i10 := zB' (M + 4) (M + 5) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (M : ℤ) (by omega) (by ring) (by ring) (by ring)
    have i11 := zA' (M + 4) (M + 5) ((M : ℚ) + 4) ((M : ℚ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 4) ((M : ℤ) + 2) ((M : ℤ) + 1) (by omega) (by push_cast; ring) (by push_cast; ring) (by ring) (by ring) (by ring)
    have i12 := zB' (M + 4) (M + 5) ((M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (by omega) (by ring) (by ring) (by ring)
    have i13 := zA' (M + 3) (M + 4) ((M : ℚ) + 3) ((M : ℚ) + 2) ((M : ℤ) + 1) ((M : ℤ) + 2) (M : ℤ) ((M : ℤ) - 1) (by omega) (by push_cast; ring) (by push_cast; ring) (by ring) (by ring) (by ring)
    have i14 := zB' (M + 3) (M + 4) ((M : ℤ) + 2) ((M : ℤ) + 1) (M : ℤ) ((M : ℤ) - 1) (by omega) (by ring) (by ring) (by ring)
    have i15 := zA' (M + 3) (M + 4) ((M : ℚ) + 3) ((M : ℚ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 3) ((M : ℤ) + 1) (M : ℤ) (by omega) (by push_cast; ring) (by push_cast; ring) (by ring) (by ring) (by ring)
    have i16 := zB' (M + 3) (M + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (M : ℤ) (by omega) (by ring) (by ring) (by ring)
    have i17 := zA' (M + 3) (M + 4) ((M : ℚ) + 3) ((M : ℚ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 4) ((M : ℤ) + 2) ((M : ℤ) + 1) (by omega) (by push_cast; ring) (by push_cast; ring) (by ring) (by ring) (by ring)
    have i18 := zB' (M + 3) (M + 4) ((M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (by omega) (by ring) (by ring) (by ring)
    have i19 := zA' (M + 2) (M + 3) ((M : ℚ) + 2) ((M : ℚ) + 2) ((M : ℤ) + 1) ((M : ℤ) + 2) (M : ℤ) ((M : ℤ) - 1) (by omega) (by push_cast; ring) (by push_cast; ring) (by ring) (by ring) (by ring)
    have i20 := zB' (M + 2) (M + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (M : ℤ) ((M : ℤ) - 1) (by omega) (by ring) (by ring) (by ring)
    have i21 := zA' (M + 2) (M + 3) ((M : ℚ) + 2) ((M : ℚ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 3) ((M : ℤ) + 1) (M : ℤ) (by omega) (by push_cast; ring) (by push_cast; ring) (by ring) (by ring) (by ring)
    have i22 := zB' (M + 2) (M + 3) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (M : ℤ) (by omega) (by ring) (by ring) (by ring)
    have i23 := zA' (M + 2) (M + 3) ((M : ℚ) + 2) ((M : ℚ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 4) ((M : ℤ) + 2) ((M : ℤ) + 1) (by omega) (by push_cast; ring) (by push_cast; ring) (by ring) (by ring) (by ring)
    have i24 := zB' (M + 2) (M + 3) ((M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (by omega) (by ring) (by ring) (by ring)
    have i25 := zA' (M + 1) (M + 2) ((M : ℚ) + 1) ((M : ℚ) + 2) ((M : ℤ) + 1) ((M : ℤ) + 2) (M : ℤ) ((M : ℤ) - 1) (by omega) (by push_cast; ring) (by push_cast; ring) (by ring) (by ring) (by ring)
    have i26 := zB' (M + 1) (M + 2) ((M : ℤ) + 2) ((M : ℤ) + 1) (M : ℤ) ((M : ℤ) - 1) (by omega) (by ring) (by ring) (by ring)
    have i27 := zA' (M + 1) (M + 2) ((M : ℚ) + 1) ((M : ℚ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 3) ((M : ℤ) + 1) (M : ℤ) (by omega) (by push_cast; ring) (by push_cast; ring) (by ring) (by ring) (by ring)
    have i28 := zB' (M + 1) (M + 2) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (M : ℤ) (by omega) (by ring) (by ring) (by ring)
    have i29 := zA' (M + 1) (M + 2) ((M : ℚ) + 1) ((M : ℚ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 4) ((M : ℤ) + 2) ((M : ℤ) + 1) (by omega) (by push_cast; ring) (by push_cast; ring) (by ring) (by ring) (by ring)
    have i30 := zB' (M + 1) (M + 2) ((M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (by omega) (by ring) (by ring) (by ring)
    have i31 := zA' M (M + 1) (M : ℚ) ((M : ℚ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 4) ((M : ℤ) + 2) ((M : ℤ) + 1) (by omega) (by push_cast; ring) (by push_cast; ring) (by ring) (by ring) (by ring)
    have i32 := zB' M (M + 1) ((M : ℤ) + 4) ((M : ℤ) + 3) ((M : ℤ) + 2) ((M : ℤ) + 1) (by omega) (by ring) (by ring) (by ring)
    have hden : (6 + 11 * (M : ℚ) + 6 * (M : ℚ) ^ 2 + (M : ℚ) ^ 3 : ℚ) ≠ 0 := by positivity
    refine (mul_eq_zero.mp (?_ : (6 + 11 * (M : ℚ) + 6 * (M : ℚ) ^ 2 + (M : ℚ) ^ 3 : ℚ) * _ = 0)).resolve_left hden
    linear_combination (1978368 + 4551680 * (M : ℚ) + 3781120 * (M : ℚ) ^ 2 + 1451520 * (M : ℚ) ^ 3 + 261632 * (M : ℚ) ^ 4 + 17920 * (M : ℚ) ^ 5) * i0 + (29675520 + 74210304 * (M : ℚ) + 70371840 * (M : ℚ) ^ 2 + 33116160 * (M : ℚ) ^ 3 + 8279040 * (M : ℚ) ^ 4 + 1053696 * (M : ℚ) ^ 5 + 53760 * (M : ℚ) ^ 6) * i1 + (-1548288 - 3569664 * (M : ℚ) - 2974720 * (M : ℚ) ^ 2 - 1146880 * (M : ℚ) ^ 3 - 207872 * (M : ℚ) ^ 4 - 14336 * (M : ℚ) ^ 5) * i2 + (-13332480 - 33453056 * (M : ℚ) - 31872512 * (M : ℚ) ^ 2 - 15088640 * (M : ℚ) ^ 3 - 3799040 * (M : ℚ) ^ 4 - 487424 * (M : ℚ) ^ 5 - 25088 * (M : ℚ) ^ 6) * i3 + (-1978368 - 4551680 * (M : ℚ) - 3781120 * (M : ℚ) ^ 2 - 1451520 * (M : ℚ) ^ 3 - 261632 * (M : ℚ) ^ 4 - 17920 * (M : ℚ) ^ 5) * i4 + (-7741440 - 19396608 * (M : ℚ) - 18443264 * (M : ℚ) ^ 2 - 8709120 * (M : ℚ) ^ 3 - 2186240 * (M : ℚ) ^ 4 - 279552 * (M : ℚ) ^ 5 - 14336 * (M : ℚ) ^ 6) * i5 + (1548288 + 3569664 * (M : ℚ) + 2974720 * (M : ℚ) ^ 2 + 1146880 * (M : ℚ) ^ 3 + 207872 * (M : ℚ) ^ 4 + 14336 * (M : ℚ) ^ 5) * i6 + (1609920 + 3436896 * (M : ℚ) + 2521088 * (M : ℚ) ^ 2 + 792768 * (M : ℚ) ^ 3 + 102208 * (M : ℚ) ^ 4 + 3552 * (M : ℚ) ^ 5) * i7 + (19319040 + 46072512 * (M : ℚ) + 40563744 * (M : ℚ) ^ 2 + 17076480 * (M : ℚ) ^ 3 + 3604800 * (M : ℚ) ^ 4 + 349248 * (M : ℚ) ^ 5 + 10656 * (M : ℚ) ^ 6) * i8 + (-2663808 - 6093248 * (M : ℚ) - 5018496 * (M : ℚ) ^ 2 - 1904896 * (M : ℚ) ^ 3 - 338688 * (M : ℚ) ^ 4 - 22848 * (M : ℚ) ^ 5) * i9 + (-25526016 - 65752896 * (M : ℚ) - 64980448 * (M : ℚ) ^ 2 - 32222080 * (M : ℚ) ^ 3 - 8577344 * (M : ℚ) ^ 4 - 1173824 * (M : ℚ) ^ 5 - 64992 * (M : ℚ) ^ 6) * i10 + (-2026560 - 4378144 * (M : ℚ) - 3281792 * (M : ℚ) ^ 2 - 1074112 * (M : ℚ) ^ 3 - 150592 * (M : ℚ) ^ 4 - 6688 * (M : ℚ) ^ 5) * i11 + (-15654912 - 39581696 * (M : ℚ) - 38119424 * (M : ℚ) ^ 2 - 18296320 * (M : ℚ) ^ 3 - 4684288 * (M : ℚ) ^ 4 - 612864 * (M : ℚ) ^ 5 - 32256 * (M : ℚ) ^ 6) * i12 + (310080 + 908080 * (M : ℚ) + 1001440 * (M : ℚ) ^ 2 + 517340 * (M : ℚ) ^ 3 + 125360 * (M : ℚ) ^ 4 + 11460 * (M : ℚ) ^ 5) * i13 + (2790720 + 9102960 * (M : ℚ) + 11737200 * (M : ℚ) ^ 2 + 7660380 * (M : ℚ) ^ 3 + 2680260 * (M : ℚ) ^ 4 + 479220 * (M : ℚ) ^ 5 + 34380 * (M : ℚ) ^ 6) * i14 + (-3274800 - 7067104 * (M : ℚ) - 5319916 * (M : ℚ) ^ 2 - 1781756 * (M : ℚ) ^ 3 - 268676 * (M : ℚ) ^ 4 - 14532 * (M : ℚ) ^ 5) * i15 + (-28542960 - 70394016 * (M : ℚ) - 65168156 * (M : ℚ) ^ 2 - 29442092 * (M : ℚ) ^ 3 - 6869932 * (M : ℚ) ^ 4 - 777076 * (M : ℚ) ^ 5 - 32136 * (M : ℚ) ^ 6) * i16 + (2001360 + 4612144 * (M : ℚ) + 3837732 * (M : ℚ) ^ 2 + 1473752 * (M : ℚ) ^ 3 + 264732 * (M : ℚ) ^ 4 + 17928 * (M : ℚ) ^ 5) * i17 + (10978560 + 32140224 * (M : ℚ) + 37086368 * (M : ℚ) ^ 2 + 21772160 * (M : ℚ) ^ 3 + 6896320 * (M : ℚ) ^ 4 + 1122496 * (M : ℚ) ^ 5 + 73632 * (M : ℚ) ^ 6) * i18 + (8522700 + 20666660 * (M : ℚ) + 18604935 * (M : ℚ) ^ 2 + 7982870 * (M : ℚ) ^ 3 + 1655865 * (M : ℚ) ^ 4 + 133970 * (M : ℚ) ^ 5) * i19 + (51136200 + 149568060 * (M : ℚ) + 173629590 * (M : ℚ) ^ 2 + 103712025 * (M : ℚ) ^ 3 + 33883800 * (M : ℚ) ^ 4 + 5771415 * (M : ℚ) ^ 5 + 401910 * (M : ℚ) ^ 6) * i20 + (-1826040 - 4479340 * (M : ℚ) - 4072450 * (M : ℚ) ^ 2 - 1750925 * (M : ℚ) ^ 3 - 360410 * (M : ℚ) ^ 4 - 28635 * (M : ℚ) ^ 5) * i21 + (6089160 + 17501860 * (M : ℚ) + 20003810 * (M : ℚ) ^ 2 + 11847775 * (M : ℚ) ^ 3 + 3879365 * (M : ℚ) ^ 4 + 670765 * (M : ℚ) ^ 5 + 48065 * (M : ℚ) ^ 6) * i22 + (-4750020 - 11990520 * (M : ℚ) - 11330725 * (M : ℚ) ^ 2 - 5106775 * (M : ℚ) ^ 3 - 1110455 * (M : ℚ) ^ 4 - 93905 * (M : ℚ) ^ 5) * i23 + (18984000 + 52590160 * (M : ℚ) + 57049440 * (M : ℚ) ^ 2 + 31504900 * (M : ℚ) ^ 3 + 9429000 * (M : ℚ) ^ 4 + 1458940 * (M : ℚ) ^ 5 + 91560 * (M : ℚ) ^ 6) * i24 + (337680 + 952740 * (M : ℚ) + 1057930 * (M : ℚ) ^ 2 + 576870 * (M : ℚ) ^ 3 + 154100 * (M : ℚ) ^ 4 + 16080 * (M : ℚ) ^ 5) * i25 + (1013040 + 3871260 * (M : ℚ) + 6032010 * (M : ℚ) ^ 2 + 4904400 * (M : ℚ) ^ 3 + 2192910 * (M : ℚ) ^ 4 + 510540 * (M : ℚ) ^ 5 + 48240 * (M : ℚ) ^ 6) * i26 + (225120 + 583570 * (M : ℚ) + 590605 * (M : ℚ) ^ 2 + 292120 * (M : ℚ) ^ 3 + 70685 * (M : ℚ) ^ 4 + 6700 * (M : ℚ) ^ 5) * i27 + (1013040 + 3716490 * (M : ℚ) + 5533195 * (M : ℚ) ^ 2 + 4282975 * (M : ℚ) ^ 3 + 1819385 * (M : ℚ) ^ 4 + 402335 * (M : ℚ) ^ 5 + 36180 * (M : ℚ) ^ 6) * i28 + (-418080 - 1182550 * (M : ℚ) - 1307505 * (M : ℚ) ^ 2 - 705845 * (M : ℚ) ^ 3 - 185925 * (M : ℚ) ^ 4 - 19095 * (M : ℚ) ^ 5) * i29 + (-16080 - 121940 * (M : ℚ) - 263980 * (M : ℚ) ^ 2 - 252925 * (M : ℚ) ^ 3 - 119595 * (M : ℚ) ^ 4 - 27135 * (M : ℚ) ^ 5 - 2345 * (M : ℚ) ^ 6) * i30 + (422100 + 1212030 * (M : ℚ) + 1366130 * (M : ℚ) ^ 2 + 754420 * (M : ℚ) ^ 3 + 203680 * (M : ℚ) ^ 4 + 21440 * (M : ℚ) ^ 5) * i31 + (-1688400 - 5270220 * (M : ℚ) - 6676550 * (M : ℚ) ^ 2 - 4383810 * (M : ℚ) ^ 3 - 1569140 * (M : ℚ) ^ 4 - 289440 * (M : ℚ) ^ 5 - 21440 * (M : ℚ) ^ 6) * i32
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast,
    Nat.cast_add, Nat.cast_ofNat, Int.cast_zero]
  linear_combination key
