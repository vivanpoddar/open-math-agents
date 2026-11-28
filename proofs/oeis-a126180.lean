import OMAStatements.S_oeis_a126180
import Mathlib

namespace OMA.P126180

open PowerSeries OMA.S_oeis_a126180

lemma hR0 : constantCoeff (R - 1) = 0 := by
  simp [R]

lemma hsub : HasSubst (R - 1) := HasSubst.of_constantCoeff_zero' hR0

lemma hone : (1 : PowerSeries ℚ).subst (R - 1) = 1 := by
  rw [← coe_substAlgHom hsub]
  exact map_one _

lemma hS : S ^ 2 = R := by
  have h2 : (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) ^ 2 = 1 + X := by
    rw [pow_two, ← PowerSeries.binomialSeries_add]
    have h := PowerSeries.binomialSeries_nat (R := ℚ) (A := ℚ) 1
    norm_num at h ⊢
    exact h
  unfold S
  rw [← subst_pow hsub, h2, subst_add hsub, subst_X hsub, hone]
  ring

lemma hS0 : constantCoeff S = 1 := by
  have e : PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) = 1 + (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) := by ring
  have hz : constantCoeff ((PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1).subst (R - 1)) = 0 :=
    constantCoeff_subst_eq_zero hR0 _ (by simp)
  unfold S
  rw [e, subst_add hsub, hone, map_add, hz]
  simp

/-- The first-order differential equation satisfied by a series of the form (P + Q sqrt(Δ)) / D. -/
lemma ode (S Δ D P Q G : PowerSeries ℚ) (hS : S ^ 2 = Δ) (hG : D * G = P + Q * S) :
    2 * Δ * Q * D * derivative ℚ G
      + (2 * Δ * Q * derivative ℚ D - (2 * Δ * derivative ℚ Q + Q * derivative ℚ Δ) * D) * G
    = 2 * Δ * Q * derivative ℚ P - (2 * Δ * derivative ℚ Q + Q * derivative ℚ Δ) * P := by
  have hS' := congrArg (derivative ℚ) hS
  have hG' := congrArg (derivative ℚ) hG
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at hS' hG'
  push_cast at hS' hG'
  linear_combination (2 * Δ * Q) * hG' - (2 * Δ * derivative ℚ Q + Q * derivative ℚ Δ) * hG
    + (Q ^ 2 * S) * hS' - (2 * Q ^ 2 * derivative ℚ S) * hS

lemma dOfNat (m : ℕ) [m.AtLeastTwo] : derivative ℚ (ofNat(m) : PowerSeries ℚ) = 0 := by
  rw [← Nat.cast_ofNat (R := PowerSeries ℚ)]
  exact Derivation.map_natCast _ _

noncomputable def G : PowerSeries ℚ := PowerSeries.mk a

/-- The series whose coefficients define the sequence. -/
noncomputable def F : PowerSeries ℚ := ((-2 + 21 * X - 73 * X ^ 2 + 99 * X ^ 3 - 45 * X ^ 4) + (2 - 15 * X + 32 * X ^ 2 - 15 * X ^ 3) * S) * (2 - 12 * X + 10 * X ^ 2 : PowerSeries ℚ)⁻¹

lemma hD0 : constantCoeff (2 - 12 * X + 10 * X ^ 2 : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hF : (2 - 12 * X + 10 * X ^ 2) * F = (-2 + 21 * X - 73 * X ^ 2 + 99 * X ^ 3 - 45 * X ^ 4) + (2 - 15 * X + 32 * X ^ 2 - 15 * X ^ 3) * S := by
  unfold F
  rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ hD0, mul_one]

lemma a_eq (j : ℕ) : a j = coeff (j + 2) F := by
  unfold a F
  congr 1
  try ring


lemma hconj : constantCoeff ((-2 + 21 * X - 73 * X ^ 2 + 99 * X ^ 3 - 45 * X ^ 4) - (2 - 15 * X + 32 * X ^ 2 - 15 * X ^ 3) * S : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hFX : F = X ^ 2 * ((-24 * X + 308 * X ^ 2 - 1440 * X ^ 3 + 3016 * X ^ 4 - 2760 * X ^ 5 + 900 * X ^ 6) * ((-2 + 21 * X - 73 * X ^ 2 + 99 * X ^ 3 - 45 * X ^ 4) - (2 - 15 * X + 32 * X ^ 2 - 15 * X ^ 3) * S : PowerSeries ℚ)⁻¹ * (2 - 12 * X + 10 * X ^ 2 : PowerSeries ℚ)⁻¹) := by
  have h1 := PowerSeries.mul_inv_cancel _ hconj
  have h2 := hS
  unfold F
  unfold R at h2
  have key : ((-2 + 21 * X - 73 * X ^ 2 + 99 * X ^ 3 - 45 * X ^ 4) + (2 - 15 * X + 32 * X ^ 2 - 15 * X ^ 3) * S) = X ^ 2 * ((-24 * X + 308 * X ^ 2 - 1440 * X ^ 3 + 3016 * X ^ 4 - 2760 * X ^ 5 + 900 * X ^ 6) * ((-2 + 21 * X - 73 * X ^ 2 + 99 * X ^ 3 - 45 * X ^ 4) - (2 - 15 * X + 32 * X ^ 2 - 15 * X ^ 3) * S : PowerSeries ℚ)⁻¹) := by
    linear_combination (-((-2 + 21 * X - 73 * X ^ 2 + 99 * X ^ 3 - 45 * X ^ 4) + (2 - 15 * X + 32 * X ^ 2 - 15 * X ^ 3) * S)) * h1
      + (-((2 - 15 * X + 32 * X ^ 2 - 15 * X ^ 3 : PowerSeries ℚ) ^ 2) * ((-2 + 21 * X - 73 * X ^ 2 + 99 * X ^ 3 - 45 * X ^ 4) - (2 - 15 * X + 32 * X ^ 2 - 15 * X ^ 3) * S : PowerSeries ℚ)⁻¹) * h2
  rw [key]
  ring

lemma hGF : X ^ 2 * G = F := by
  ext j
  rw [hFX, coeff_X_pow_mul', coeff_X_pow_mul']
  by_cases hj : 2 ≤ j
  · rw [if_pos hj, if_pos hj, G, coeff_mk, a_eq, hFX]
    have e : j - 2 + 2 = j := by omega
    rw [e, coeff_X_pow_mul', if_pos hj]
  · rw [if_neg hj, if_neg hj]

lemma hG : X ^ 2 * (2 - 12 * X + 10 * X ^ 2) * G = (-2 + 21 * X - 73 * X ^ 2 + 99 * X ^ 3 - 45 * X ^ 4) + (2 - 15 * X + 32 * X ^ 2 - 15 * X ^ 3) * S := by
  have e : X ^ 2 * (2 - 12 * X + 10 * X ^ 2) * G = (2 - 12 * X + 10 * X ^ 2) * (X ^ 2 * G) := by ring
  rw [e, hGF]
  exact hF

lemma dP : derivative ℚ (-2 + 21 * X - 73 * X ^ 2 + 99 * X ^ 3 - 45 * X ^ 4 : PowerSeries ℚ) = 21 - 146 * X + 297 * X ^ 2 - 180 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dQ : derivative ℚ (2 - 15 * X + 32 * X ^ 2 - 15 * X ^ 3 : PowerSeries ℚ) = -15 + 64 * X - 45 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dDl : derivative ℚ (1 - 6 * X + 5 * X ^ 2 : PowerSeries ℚ) = -6 + 10 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dD : derivative ℚ (X ^ 2 * (2 - 12 * X + 10 * X ^ 2) : PowerSeries ℚ) = 4 * X - 36 * X ^ 2 + 40 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring


lemma hE0 : (8 * X ^ 2 - 156 * X ^ 3 + 1216 * X ^ 4 - 4836 * X ^ 5 + 10408 * X ^ 6 - 11940 * X ^ 7 + 6800 * X ^ 8 - 1500 * X ^ 9) * derivative ℚ G + (16 * X - 276 * X ^ 2 + 1820 * X ^ 3 - 5784 * X ^ 4 + 9304 * X ^ 5 - 7380 * X ^ 6 + 2300 * X ^ 7) * G = 72 * X ^ 2 - 944 * X ^ 3 + 4560 * X ^ 4 - 10048 * X ^ 5 + 9960 * X ^ 6 - 3600 * X ^ 7 := by
  have h := ode S R (X ^ 2 * (2 - 12 * X + 10 * X ^ 2)) (-2 + 21 * X - 73 * X ^ 2 + 99 * X ^ 3 - 45 * X ^ 4) (2 - 15 * X + 32 * X ^ 2 - 15 * X ^ 3) G hS hG
  rw [dP, dQ, dD] at h
  unfold R at h
  rw [dDl] at h
  linear_combination h

lemma hE1 : (8 * X ^ 2 - 156 * X ^ 3 + 1216 * X ^ 4 - 4836 * X ^ 5 + 10408 * X ^ 6 - 11940 * X ^ 7 + 6800 * X ^ 8 - 1500 * X ^ 9) * derivative ℚ (derivative ℚ G) + (32 * X - 744 * X ^ 2 + 6684 * X ^ 3 - 29964 * X ^ 4 + 71752 * X ^ 5 - 90960 * X ^ 6 + 56700 * X ^ 7 - 13500 * X ^ 8) * derivative ℚ G + (16 - 552 * X + 5460 * X ^ 2 - 23136 * X ^ 3 + 46520 * X ^ 4 - 44280 * X ^ 5 + 16100 * X ^ 6) * G
    = 144 * X - 2832 * X ^ 2 + 18240 * X ^ 3 - 50240 * X ^ 4 + 59760 * X ^ 5 - 25200 * X ^ 6 := by
  have h := congrArg (derivative ℚ) hE0
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero] at h
  push_cast at h
  linear_combination h


lemma hu : (8 - 156 * X + 1216 * X ^ 2 - 4836 * X ^ 3 + 10408 * X ^ 4 - 11940 * X ^ 5 + 6800 * X ^ 6 - 1500 * X ^ 7 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma hT : (-478 * X ^ 2 + 4620 * X ^ 3 - 12902 * X ^ 4 + 8760 * X ^ 5) * derivative ℚ (derivative ℚ G) + (1070 * X - 7077 * X ^ 2 + 12166 * X ^ 3 + 1485 * X ^ 4) * derivative ℚ G + (5008 - 28455 * X + 24587 * X ^ 2) * G - (18234 * X - 38484 * X ^ 2) = 0 := by
  have hc : (X ^ 2 * (8 - 156 * X + 1216 * X ^ 2 - 4836 * X ^ 3 + 10408 * X ^ 4 - 11940 * X ^ 5 + 6800 * X ^ 6 - 1500 * X ^ 7) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu
  have hm : (X ^ 2 * (8 - 156 * X + 1216 * X ^ 2 - 4836 * X ^ 3 + 10408 * X ^ 4 - 11940 * X ^ 5 + 6800 * X ^ 6 - 1500 * X ^ 7)) ^ 2 * ((-478 * X ^ 2 + 4620 * X ^ 3 - 12902 * X ^ 4 + 8760 * X ^ 5) * derivative ℚ (derivative ℚ G) + (1070 * X - 7077 * X ^ 2 + 12166 * X ^ 3 + 1485 * X ^ 4) * derivative ℚ G + (5008 - 28455 * X + 24587 * X ^ 2) * G - (18234 * X - 38484 * X ^ 2)) = 0 := by
    linear_combination (23856 * X ^ 3 - 727008 * X ^ 4 + 9547556 * X ^ 5 - 70748448 * X ^ 6 + 325408672 * X ^ 7 - 963582720 * X ^ 8 + 1846784392 * X ^ 9 - 2250055200 * X ^ 10 + 1666336400 * X ^ 11 - 679020000 * X ^ 12 + 116032500 * X ^ 13) * hE0 + (-3824 * X ^ 4 + 111528 * X ^ 5 - 1405184 * X ^ 6 + 10012320 * X ^ 7 - 44372736 * X ^ 8 + 126838512 * X ^ 9 - 235060576 * X ^ 10 + 277356960 * X ^ 11 - 199258000 * X ^ 12 + 78921000 * X ^ 13 - 13140000 * X ^ 14) * hE1
  exact (mul_eq_zero.mp hm).resolve_left (pow_ne_zero _ hc)

/-- Iterated derivative. -/
noncomputable def dn : ℕ → PowerSeries ℚ → PowerSeries ℚ
  | 0, f => f
  | (j + 1), f => dn j (derivative ℚ f)

lemma coeff_dn (j : ℕ) : ∀ (m : ℕ) (f : PowerSeries ℚ),
    coeff m (dn j f) = coeff (m + j) f * ((m + j).descFactorial j : ℚ) := by
  induction j with
  | zero =>
    intro m f
    simp [dn]
  | succ j ih =>
    intro m f
    rw [dn, ih, coeff_derivative, show m + (j + 1) = m + j + 1 from rfl, Nat.succ_descFactorial_succ]
    push_cast
    ring

lemma coeff_term (b : ℕ → ℚ) (i j e t : ℕ) (he : e = i + j) (hi : i ≤ t) :
    coeff t (X ^ e * dn j (PowerSeries.mk b)) = b (t - i) * ((t - i).descFactorial j : ℚ) := by
  subst he
  rw [coeff_X_pow_mul']
  by_cases h : i + j ≤ t
  · rw [if_pos h, coeff_dn, coeff_mk]
    have e1 : t - (i + j) + j = t - i := by omega
    rw [e1]
  · rw [if_neg h]
    have hz : (t - i).descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [hz]
    simp

lemma df1 (t : ℕ) : (t.descFactorial 1 : ℚ) = t := by
  simp

lemma df2 (t : ℕ) : (t.descFactorial 2 : ℚ) = t * ((t : ℚ) - 1) := by
  rcases t with _ | t
  · simp
  · rw [Nat.succ_descFactorial_succ, Nat.descFactorial_one]
    push_cast
    ring

lemma df3 (t : ℕ) : (t.descFactorial 3 : ℚ) = t * ((t : ℚ) - 1) * ((t : ℚ) - 2) := by
  rcases t with _ | _ | t
  · simp
  · simp [Nat.descFactorial]
  · rw [Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ, Nat.descFactorial_one]
    push_cast
    ring

lemma dn0 : dn 0 (PowerSeries.mk a) = G := rfl

lemma dn1 : dn 1 (PowerSeries.mk a) = derivative ℚ G := rfl

lemma dn2 : dn 2 (PowerSeries.mk a) = derivative ℚ (derivative ℚ G) := rfl

lemma dn3 : dn 3 (PowerSeries.mk a) = derivative ℚ (derivative ℚ (derivative ℚ G)) := rfl


lemma hTC : C (-478 : ℚ) * (X ^ 2 * dn 2 (PowerSeries.mk a))
      + C (4620 : ℚ) * (X ^ 3 * dn 2 (PowerSeries.mk a))
      + C (-12902 : ℚ) * (X ^ 4 * dn 2 (PowerSeries.mk a))
      + C (8760 : ℚ) * (X ^ 5 * dn 2 (PowerSeries.mk a))
      + C (1070 : ℚ) * (X ^ 1 * dn 1 (PowerSeries.mk a))
      + C (-7077 : ℚ) * (X ^ 2 * dn 1 (PowerSeries.mk a))
      + C (12166 : ℚ) * (X ^ 3 * dn 1 (PowerSeries.mk a))
      + C (1485 : ℚ) * (X ^ 4 * dn 1 (PowerSeries.mk a))
      + C (5008 : ℚ) * (X ^ 0 * dn 0 (PowerSeries.mk a))
      + C (-28455 : ℚ) * (X ^ 1 * dn 0 (PowerSeries.mk a))
      + C (24587 : ℚ) * (X ^ 2 * dn 0 (PowerSeries.mk a))
      - (C (18234 : ℚ) * X ^ 1 + C (-38484 : ℚ) * X ^ 2) = 0 := by
  have h := hT
  simp only [dn0, dn1, dn2, dn3]
  simp only [map_ofNat, map_neg, map_one]
  linear_combination h


lemma hrec (N : ℕ) :
    (-478 * ((N : ℚ) + 4) ^ 2 + 1548 * ((N : ℚ) + 4) + 5008) * a (N + 4)
      + (4620 * ((N : ℚ) + 4) ^ 2 - 20937 * ((N : ℚ) + 4) - 12138) * a (N + 3)
      + (-12902 * ((N : ℚ) + 4) ^ 2 + 76676 * ((N : ℚ) + 4) - 77157) * a (N + 2)
      + (8760 * ((N : ℚ) + 4) ^ 2 - 59835 * ((N : ℚ) + 4) + 100665) * a (N + 1) = 0 := by
  have h := congrArg (coeff (N + 4)) hTC
  have e0_2 := coeff_term a 0 2 2 (N + 4) rfl (by omega)
  have e1_2 := coeff_term a 1 2 3 (N + 4) rfl (by omega)
  have e2_2 := coeff_term a 2 2 4 (N + 4) rfl (by omega)
  have e3_2 := coeff_term a 3 2 5 (N + 4) rfl (by omega)
  have e0_1 := coeff_term a 0 1 1 (N + 4) rfl (by omega)
  have e1_1 := coeff_term a 1 1 2 (N + 4) rfl (by omega)
  have e2_1 := coeff_term a 2 1 3 (N + 4) rfl (by omega)
  have e3_1 := coeff_term a 3 1 4 (N + 4) rfl (by omega)
  have e0_0 := coeff_term a 0 0 0 (N + 4) rfl (by omega)
  have e1_0 := coeff_term a 1 0 1 (N + 4) rfl (by omega)
  have e2_0 := coeff_term a 2 0 2 (N + 4) rfl (by omega)
  have s1 : coeff (N + 4) (X ^ 1 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s2 : coeff (N + 4) (X ^ 2 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have t1 : N + 4 - 1 = N + 3 := by omega
  have t2 : N + 4 - 2 = N + 2 := by omega
  have t3 : N + 4 - 3 = N + 1 := by omega
  simp only [LinearMap.map_add, LinearMap.map_sub, coeff_C_mul, e0_2, e1_2, e2_2, e3_2, e0_1, e1_1, e2_1, e3_1, e0_0, e1_0, e2_0, s1, s2, LinearMap.map_zero,
    mul_zero, sub_zero, add_zero] at h
  simp only [t1, t2, t3, Nat.sub_zero, df1, df2, df3, Nat.descFactorial_zero, Nat.cast_one,
    mul_one] at h
  push_cast at h
  linear_combination h

end OMA.P126180

theorem OMA.solution : type_of% @OMA.S_oeis_a126180.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 4 := ⟨n - 4, by omega⟩
  have h := OMA.P126180.hrec N
  have t1 : N + 4 - 1 = N + 3 := by omega
  have t2 : N + 4 - 2 = N + 2 := by omega
  have t3 : N + 4 - 3 = N + 1 := by omega
  simp only [t1, t2, t3]
  push_cast
  linear_combination h
