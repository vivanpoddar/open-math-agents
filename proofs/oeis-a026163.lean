import OMAStatements.S_oeis_a026163
import Mathlib

namespace OMA.P026163

open PowerSeries OMA.S_oeis_a026163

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
noncomputable def F : PowerSeries ℚ := ((1 - 6 * X + 10 * X ^ 2 - 9 * X ^ 4 + 2 * X ^ 5) + (-1 + 5 * X - 7 * X ^ 2 + X ^ 3 + 2 * X ^ 4) * S) * (2 : PowerSeries ℚ)⁻¹

lemma hD0 : constantCoeff (2 : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hF : (2) * F = (1 - 6 * X + 10 * X ^ 2 - 9 * X ^ 4 + 2 * X ^ 5) + (-1 + 5 * X - 7 * X ^ 2 + X ^ 3 + 2 * X ^ 4) * S := by
  unfold F
  rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ hD0, mul_one]

lemma a_eq (j : ℕ) : a j = coeff (j + 7) F := by
  unfold a F
  congr 1
  try ring


lemma hconj : constantCoeff ((1 - 6 * X + 10 * X ^ 2 - 9 * X ^ 4 + 2 * X ^ 5) - (-1 + 5 * X - 7 * X ^ 2 + X ^ 3 + 2 * X ^ 4) * S : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hFX : F = X ^ 7 * ((4 * X - 16 * X ^ 2 + 16 * X ^ 3) * ((1 - 6 * X + 10 * X ^ 2 - 9 * X ^ 4 + 2 * X ^ 5) - (-1 + 5 * X - 7 * X ^ 2 + X ^ 3 + 2 * X ^ 4) * S : PowerSeries ℚ)⁻¹ * (2 : PowerSeries ℚ)⁻¹) := by
  have h1 := PowerSeries.mul_inv_cancel _ hconj
  have h2 := hS
  unfold F
  unfold R at h2
  have key : ((1 - 6 * X + 10 * X ^ 2 - 9 * X ^ 4 + 2 * X ^ 5) + (-1 + 5 * X - 7 * X ^ 2 + X ^ 3 + 2 * X ^ 4) * S) = X ^ 7 * ((4 * X - 16 * X ^ 2 + 16 * X ^ 3) * ((1 - 6 * X + 10 * X ^ 2 - 9 * X ^ 4 + 2 * X ^ 5) - (-1 + 5 * X - 7 * X ^ 2 + X ^ 3 + 2 * X ^ 4) * S : PowerSeries ℚ)⁻¹) := by
    linear_combination (-((1 - 6 * X + 10 * X ^ 2 - 9 * X ^ 4 + 2 * X ^ 5) + (-1 + 5 * X - 7 * X ^ 2 + X ^ 3 + 2 * X ^ 4) * S)) * h1
      + (-((-1 + 5 * X - 7 * X ^ 2 + X ^ 3 + 2 * X ^ 4 : PowerSeries ℚ) ^ 2) * ((1 - 6 * X + 10 * X ^ 2 - 9 * X ^ 4 + 2 * X ^ 5) - (-1 + 5 * X - 7 * X ^ 2 + X ^ 3 + 2 * X ^ 4) * S : PowerSeries ℚ)⁻¹) * h2
  rw [key]
  ring

lemma hGF : X ^ 7 * G = F := by
  ext j
  rw [hFX, coeff_X_pow_mul', coeff_X_pow_mul']
  by_cases hj : 7 ≤ j
  · rw [if_pos hj, if_pos hj, G, coeff_mk, a_eq, hFX]
    have e : j - 7 + 7 = j := by omega
    rw [e, coeff_X_pow_mul', if_pos hj]
  · rw [if_neg hj, if_neg hj]

lemma hG : X ^ 7 * (2) * G = (1 - 6 * X + 10 * X ^ 2 - 9 * X ^ 4 + 2 * X ^ 5) + (-1 + 5 * X - 7 * X ^ 2 + X ^ 3 + 2 * X ^ 4) * S := by
  have e : X ^ 7 * (2) * G = (2) * (X ^ 7 * G) := by ring
  rw [e, hGF]
  exact hF

lemma dP : derivative ℚ (1 - 6 * X + 10 * X ^ 2 - 9 * X ^ 4 + 2 * X ^ 5 : PowerSeries ℚ) = -6 + 20 * X - 36 * X ^ 3 + 10 * X ^ 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dQ : derivative ℚ (-1 + 5 * X - 7 * X ^ 2 + X ^ 3 + 2 * X ^ 4 : PowerSeries ℚ) = 5 - 14 * X + 3 * X ^ 2 + 8 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dDl : derivative ℚ (1 - 2 * X - 3 * X ^ 2 : PowerSeries ℚ) = -2 - 6 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dD : derivative ℚ (X ^ 7 * (2) : PowerSeries ℚ) = 14 * X ^ 6 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring


lemma hE0 : (-4 * X ^ 7 + 28 * X ^ 8 - 56 * X ^ 9 + 84 * X ^ 11 - 28 * X ^ 12 - 24 * X ^ 13) * derivative ℚ G + (-28 * X ^ 6 + 172 * X ^ 7 - 288 * X ^ 8 - 32 * X ^ 9 + 332 * X ^ 10 - 76 * X ^ 11 - 48 * X ^ 12) * G = -32 * X ^ 7 + 128 * X ^ 8 - 128 * X ^ 9 := by
  have h := ode S R (X ^ 7 * (2)) (1 - 6 * X + 10 * X ^ 2 - 9 * X ^ 4 + 2 * X ^ 5) (-1 + 5 * X - 7 * X ^ 2 + X ^ 3 + 2 * X ^ 4) G hS hG
  rw [dP, dQ, dD] at h
  unfold R at h
  rw [dDl] at h
  linear_combination h

lemma hE1 : (-4 * X ^ 7 + 28 * X ^ 8 - 56 * X ^ 9 + 84 * X ^ 11 - 28 * X ^ 12 - 24 * X ^ 13) * derivative ℚ (derivative ℚ G) + (-56 * X ^ 6 + 396 * X ^ 7 - 792 * X ^ 8 - 32 * X ^ 9 + 1256 * X ^ 10 - 412 * X ^ 11 - 360 * X ^ 12) * derivative ℚ G + (-168 * X ^ 5 + 1204 * X ^ 6 - 2304 * X ^ 7 - 288 * X ^ 8 + 3320 * X ^ 9 - 836 * X ^ 10 - 576 * X ^ 11) * G
    = -224 * X ^ 6 + 1024 * X ^ 7 - 1152 * X ^ 8 := by
  have h := congrArg (derivative ℚ) hE0
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero] at h
  push_cast at h
  linear_combination h


lemma hu : (-4 + 28 * X - 56 * X ^ 2 + 84 * X ^ 4 - 28 * X ^ 5 - 24 * X ^ 6 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma hT : (-3 * X ^ 2 - 3 * X ^ 3 + 64 * X ^ 4 - 47 * X ^ 5 - 111 * X ^ 6) * derivative ℚ (derivative ℚ G) + (7 * X - 114 * X ^ 2 + 374 * X ^ 3 - 43 * X ^ 4 - 624 * X ^ 5) * derivative ℚ G + (217 - 336 * X - 554 * X ^ 2 + 231 * X ^ 3 - 582 * X ^ 4) * G - (224 * X) = 0 := by
  have hc : (X ^ 7 * (-4 + 28 * X - 56 * X ^ 2 + 84 * X ^ 4 - 28 * X ^ 5 - 24 * X ^ 6) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu
  have hm : (X ^ 7 * (-4 + 28 * X - 56 * X ^ 2 + 84 * X ^ 4 - 28 * X ^ 5 - 24 * X ^ 6)) ^ 2 * ((-3 * X ^ 2 - 3 * X ^ 3 + 64 * X ^ 4 - 47 * X ^ 5 - 111 * X ^ 6) * derivative ℚ (derivative ℚ G) + (7 * X - 114 * X ^ 2 + 374 * X ^ 3 - 43 * X ^ 4 - 624 * X ^ 5) * derivative ℚ G + (217 - 336 * X - 554 * X ^ 2 + 231 * X ^ 3 - 582 * X ^ 4) * G - (224 * X)) = 0 := by
    linear_combination (-196 * X ^ 8 + 1672 * X ^ 9 - 2684 * X ^ 10 - 13420 * X ^ 11 + 47692 * X ^ 12 - 13524 * X ^ 13 - 102732 * X ^ 14 + 69420 * X ^ 15 + 82904 * X ^ 16 - 44148 * X ^ 17 - 24984 * X ^ 18) * hE0 + (12 * X ^ 9 - 72 * X ^ 10 - 172 * X ^ 11 + 2148 * X ^ 12 - 4708 * X ^ 13 - 644 * X ^ 14 + 11748 * X ^ 15 - 5668 * X ^ 16 - 9544 * X ^ 17 + 4236 * X ^ 18 + 2664 * X ^ 19) * hE1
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


lemma hTC : C (-3 : ℚ) * (X ^ 2 * dn 2 (PowerSeries.mk a))
      + C (-3 : ℚ) * (X ^ 3 * dn 2 (PowerSeries.mk a))
      + C (64 : ℚ) * (X ^ 4 * dn 2 (PowerSeries.mk a))
      + C (-47 : ℚ) * (X ^ 5 * dn 2 (PowerSeries.mk a))
      + C (-111 : ℚ) * (X ^ 6 * dn 2 (PowerSeries.mk a))
      + C (7 : ℚ) * (X ^ 1 * dn 1 (PowerSeries.mk a))
      + C (-114 : ℚ) * (X ^ 2 * dn 1 (PowerSeries.mk a))
      + C (374 : ℚ) * (X ^ 3 * dn 1 (PowerSeries.mk a))
      + C (-43 : ℚ) * (X ^ 4 * dn 1 (PowerSeries.mk a))
      + C (-624 : ℚ) * (X ^ 5 * dn 1 (PowerSeries.mk a))
      + C (217 : ℚ) * (X ^ 0 * dn 0 (PowerSeries.mk a))
      + C (-336 : ℚ) * (X ^ 1 * dn 0 (PowerSeries.mk a))
      + C (-554 : ℚ) * (X ^ 2 * dn 0 (PowerSeries.mk a))
      + C (231 : ℚ) * (X ^ 3 * dn 0 (PowerSeries.mk a))
      + C (-582 : ℚ) * (X ^ 4 * dn 0 (PowerSeries.mk a))
      - (C (224 : ℚ) * X ^ 1) = 0 := by
  have h := hT
  simp only [dn0, dn1, dn2, dn3]
  simp only [map_ofNat, map_neg, map_one]
  linear_combination h


lemma hrec (N : ℕ) :
    (-3 * ((N : ℚ) + 5) ^ 2 + 10 * ((N : ℚ) + 5) + 217) * a (N + 5)
      + (-3 * ((N : ℚ) + 5) ^ 2 - 105 * ((N : ℚ) + 5) - 228) * a (N + 4)
      + (64 * ((N : ℚ) + 5) ^ 2 + 54 * ((N : ℚ) + 5) - 918) * a (N + 3)
      + (-47 * ((N : ℚ) + 5) ^ 2 + 286 * ((N : ℚ) + 5) - 204) * a (N + 2)
      + (-111 * ((N : ℚ) + 5) ^ 2 + 375 * ((N : ℚ) + 5) - 306) * a (N + 1) = 0 := by
  have h := congrArg (coeff (N + 5)) hTC
  have e0_2 := coeff_term a 0 2 2 (N + 5) rfl (by omega)
  have e1_2 := coeff_term a 1 2 3 (N + 5) rfl (by omega)
  have e2_2 := coeff_term a 2 2 4 (N + 5) rfl (by omega)
  have e3_2 := coeff_term a 3 2 5 (N + 5) rfl (by omega)
  have e4_2 := coeff_term a 4 2 6 (N + 5) rfl (by omega)
  have e0_1 := coeff_term a 0 1 1 (N + 5) rfl (by omega)
  have e1_1 := coeff_term a 1 1 2 (N + 5) rfl (by omega)
  have e2_1 := coeff_term a 2 1 3 (N + 5) rfl (by omega)
  have e3_1 := coeff_term a 3 1 4 (N + 5) rfl (by omega)
  have e4_1 := coeff_term a 4 1 5 (N + 5) rfl (by omega)
  have e0_0 := coeff_term a 0 0 0 (N + 5) rfl (by omega)
  have e1_0 := coeff_term a 1 0 1 (N + 5) rfl (by omega)
  have e2_0 := coeff_term a 2 0 2 (N + 5) rfl (by omega)
  have e3_0 := coeff_term a 3 0 3 (N + 5) rfl (by omega)
  have e4_0 := coeff_term a 4 0 4 (N + 5) rfl (by omega)
  have s1 : coeff (N + 5) (X ^ 1 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have t1 : N + 5 - 1 = N + 4 := by omega
  have t2 : N + 5 - 2 = N + 3 := by omega
  have t3 : N + 5 - 3 = N + 2 := by omega
  have t4 : N + 5 - 4 = N + 1 := by omega
  simp only [LinearMap.map_add, LinearMap.map_sub, coeff_C_mul, e0_2, e1_2, e2_2, e3_2, e4_2, e0_1, e1_1, e2_1, e3_1, e4_1, e0_0, e1_0, e2_0, e3_0, e4_0, s1, LinearMap.map_zero,
    mul_zero, sub_zero, add_zero] at h
  simp only [t1, t2, t3, t4, Nat.sub_zero, df1, df2, df3, Nat.descFactorial_zero, Nat.cast_one,
    mul_one] at h
  push_cast at h
  linear_combination h

end OMA.P026163

theorem OMA.solution : type_of% @OMA.S_oeis_a026163.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 5 := ⟨n - 5, by omega⟩
  have h := OMA.P026163.hrec N
  have t1 : N + 5 - 1 = N + 4 := by omega
  have t2 : N + 5 - 2 = N + 3 := by omega
  have t3 : N + 5 - 3 = N + 2 := by omega
  have t4 : N + 5 - 4 = N + 1 := by omega
  simp only [t1, t2, t3, t4]
  push_cast
  linear_combination h
