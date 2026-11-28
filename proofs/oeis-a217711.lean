import OMAStatements.S_oeis_a217711
import Mathlib

namespace OMA.P217711

open PowerSeries OMA.S_oeis_a217711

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
noncomputable def F : PowerSeries ℚ := ((-1 + 12 * X - 52 * X ^ 2 + 88 * X ^ 3 - 32 * X ^ 4) + (1 - 10 * X + 34 * X ^ 2 - 36 * X ^ 3) * S) * (2 - 24 * X + 96 * X ^ 2 - 128 * X ^ 3 : PowerSeries ℚ)⁻¹

lemma hD0 : constantCoeff (2 - 24 * X + 96 * X ^ 2 - 128 * X ^ 3 : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hF : (2 - 24 * X + 96 * X ^ 2 - 128 * X ^ 3) * F = (-1 + 12 * X - 52 * X ^ 2 + 88 * X ^ 3 - 32 * X ^ 4) + (1 - 10 * X + 34 * X ^ 2 - 36 * X ^ 3) * S := by
  unfold F
  rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ hD0, mul_one]

lemma a_eq (j : ℕ) : a j = coeff (j + 1) F := by
  unfold a F
  congr 1
  try ring


lemma hconj : constantCoeff ((-1 + 12 * X - 52 * X ^ 2 + 88 * X ^ 3 - 32 * X ^ 4) - (1 - 10 * X + 34 * X ^ 2 - 36 * X ^ 3) * S : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hFX : F = X ^ 1 * ((-4 * X ^ 3 + 32 * X ^ 4 - 16 * X ^ 5 - 448 * X ^ 6 + 1024 * X ^ 7) * ((-1 + 12 * X - 52 * X ^ 2 + 88 * X ^ 3 - 32 * X ^ 4) - (1 - 10 * X + 34 * X ^ 2 - 36 * X ^ 3) * S : PowerSeries ℚ)⁻¹ * (2 - 24 * X + 96 * X ^ 2 - 128 * X ^ 3 : PowerSeries ℚ)⁻¹) := by
  have h1 := PowerSeries.mul_inv_cancel _ hconj
  have h2 := hS
  unfold F
  unfold R at h2
  have key : ((-1 + 12 * X - 52 * X ^ 2 + 88 * X ^ 3 - 32 * X ^ 4) + (1 - 10 * X + 34 * X ^ 2 - 36 * X ^ 3) * S) = X ^ 1 * ((-4 * X ^ 3 + 32 * X ^ 4 - 16 * X ^ 5 - 448 * X ^ 6 + 1024 * X ^ 7) * ((-1 + 12 * X - 52 * X ^ 2 + 88 * X ^ 3 - 32 * X ^ 4) - (1 - 10 * X + 34 * X ^ 2 - 36 * X ^ 3) * S : PowerSeries ℚ)⁻¹) := by
    linear_combination (-((-1 + 12 * X - 52 * X ^ 2 + 88 * X ^ 3 - 32 * X ^ 4) + (1 - 10 * X + 34 * X ^ 2 - 36 * X ^ 3) * S)) * h1
      + (-((1 - 10 * X + 34 * X ^ 2 - 36 * X ^ 3 : PowerSeries ℚ) ^ 2) * ((-1 + 12 * X - 52 * X ^ 2 + 88 * X ^ 3 - 32 * X ^ 4) - (1 - 10 * X + 34 * X ^ 2 - 36 * X ^ 3) * S : PowerSeries ℚ)⁻¹) * h2
  rw [key]
  ring

lemma hGF : X ^ 1 * G = F := by
  ext j
  rw [hFX, coeff_X_pow_mul', coeff_X_pow_mul']
  by_cases hj : 1 ≤ j
  · rw [if_pos hj, if_pos hj, G, coeff_mk, a_eq, hFX]
    have e : j - 1 + 1 = j := by omega
    rw [e, coeff_X_pow_mul', if_pos hj]
  · rw [if_neg hj, if_neg hj]

lemma hG : X ^ 1 * (2 - 24 * X + 96 * X ^ 2 - 128 * X ^ 3) * G = (-1 + 12 * X - 52 * X ^ 2 + 88 * X ^ 3 - 32 * X ^ 4) + (1 - 10 * X + 34 * X ^ 2 - 36 * X ^ 3) * S := by
  have e : X ^ 1 * (2 - 24 * X + 96 * X ^ 2 - 128 * X ^ 3) * G = (2 - 24 * X + 96 * X ^ 2 - 128 * X ^ 3) * (X ^ 1 * G) := by ring
  rw [e, hGF]
  exact hF

lemma dP : derivative ℚ (-1 + 12 * X - 52 * X ^ 2 + 88 * X ^ 3 - 32 * X ^ 4 : PowerSeries ℚ) = 12 - 104 * X + 264 * X ^ 2 - 128 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dQ : derivative ℚ (1 - 10 * X + 34 * X ^ 2 - 36 * X ^ 3 : PowerSeries ℚ) = -10 + 68 * X - 108 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dDl : derivative ℚ (1 - 4 * X : PowerSeries ℚ) = -4 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dD : derivative ℚ (X ^ 1 * (2 - 24 * X + 96 * X ^ 2 - 128 * X ^ 3) : PowerSeries ℚ) = 2 - 48 * X + 288 * X ^ 2 - 512 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring


lemma hE0 : (4 * X - 104 * X ^ 2 + 1160 * X ^ 3 - 7184 * X ^ 4 + 26624 * X ^ 5 - 58880 * X ^ 6 + 71680 * X ^ 7 - 36864 * X ^ 8) * derivative ℚ G + (4 - 104 * X + 1128 * X ^ 2 - 6640 * X ^ 3 + 22880 * X ^ 4 - 45696 * X ^ 5 + 47616 * X ^ 6 - 18432 * X ^ 7) * G = 16 * X ^ 3 - 96 * X ^ 4 - 256 * X ^ 5 + 2688 * X ^ 6 - 4608 * X ^ 7 := by
  have h := ode S R (X ^ 1 * (2 - 24 * X + 96 * X ^ 2 - 128 * X ^ 3)) (-1 + 12 * X - 52 * X ^ 2 + 88 * X ^ 3 - 32 * X ^ 4) (1 - 10 * X + 34 * X ^ 2 - 36 * X ^ 3) G hS hG
  rw [dP, dQ, dD] at h
  unfold R at h
  rw [dDl] at h
  linear_combination h

lemma hE1 : (4 * X - 104 * X ^ 2 + 1160 * X ^ 3 - 7184 * X ^ 4 + 26624 * X ^ 5 - 58880 * X ^ 6 + 71680 * X ^ 7 - 36864 * X ^ 8) * derivative ℚ (derivative ℚ G) + (8 - 312 * X + 4608 * X ^ 2 - 35376 * X ^ 3 + 156000 * X ^ 4 - 398976 * X ^ 5 + 549376 * X ^ 6 - 313344 * X ^ 7) * derivative ℚ G + (-104 + 2256 * X - 19920 * X ^ 2 + 91520 * X ^ 3 - 228480 * X ^ 4 + 285696 * X ^ 5 - 129024 * X ^ 6) * G
    = 48 * X ^ 2 - 384 * X ^ 3 - 1280 * X ^ 4 + 16128 * X ^ 5 - 32256 * X ^ 6 := by
  have h := congrArg (derivative ℚ) hE0
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero] at h
  push_cast at h
  linear_combination h


lemma hu : (4 - 104 * X + 1160 * X ^ 2 - 7184 * X ^ 3 + 26624 * X ^ 4 - 58880 * X ^ 5 + 71680 * X ^ 6 - 36864 * X ^ 7 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma hT : (-25 * X ^ 2 - 25 * X ^ 3 + 1188 * X ^ 4 - 1904 * X ^ 5 - 3392 * X ^ 6) * derivative ℚ (derivative ℚ G) + (3264 * X - 47305 * X ^ 2 + 263666 * X ^ 3 - 641008 * X ^ 4 + 537312 * X ^ 5) * derivative ℚ G + (3314 - 47255 * X + 234978 * X ^ 2 - 493968 * X ^ 3 + 271200 * X ^ 4) * G - (12956 * X ^ 3 + 67800 * X ^ 4) = 0 := by
  have hc : (X ^ 1 * (4 - 104 * X + 1160 * X ^ 2 - 7184 * X ^ 3 + 26624 * X ^ 4 - 58880 * X ^ 5 + 71680 * X ^ 6 - 36864 * X ^ 7) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu
  have hm : (X ^ 1 * (4 - 104 * X + 1160 * X ^ 2 - 7184 * X ^ 3 + 26624 * X ^ 4 - 58880 * X ^ 5 + 71680 * X ^ 6 - 36864 * X ^ 7)) ^ 2 * ((-25 * X ^ 2 - 25 * X ^ 3 + 1188 * X ^ 4 - 1904 * X ^ 5 - 3392 * X ^ 6) * derivative ℚ (derivative ℚ G) + (3264 * X - 47305 * X ^ 2 + 263666 * X ^ 3 - 641008 * X ^ 4 + 537312 * X ^ 5) * derivative ℚ G + (3314 - 47255 * X + 234978 * X ^ 2 - 493968 * X ^ 3 + 271200 * X ^ 4) * G - (12956 * X ^ 3 + 67800 * X ^ 4)) = 0 := by
    linear_combination (13256 * X ^ 2 - 536276 * X ^ 3 + 9858520 * X ^ 4 - 108690984 * X ^ 5 + 798380880 * X ^ 6 - 4101591296 * X ^ 7 + 15034115328 * X ^ 8 - 39305134080 * X ^ 9 + 71800385536 * X ^ 10 - 87239229440 * X ^ 11 + 63411519488 * X ^ 12 - 20870332416 * X ^ 13) * hE0 + (-100 * X ^ 3 + 2500 * X ^ 4 - 21648 * X ^ 5 + 19432 * X ^ 6 + 1076528 * X ^ 7 - 9584064 * X ^ 8 + 41052928 * X ^ 9 - 97143808 * X ^ 10 + 107876352 * X ^ 11 + 19447808 * X ^ 12 - 172949504 * X ^ 13 + 125042688 * X ^ 14) * hE1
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


lemma hTC : C (-25 : ℚ) * (X ^ 2 * dn 2 (PowerSeries.mk a))
      + C (-25 : ℚ) * (X ^ 3 * dn 2 (PowerSeries.mk a))
      + C (1188 : ℚ) * (X ^ 4 * dn 2 (PowerSeries.mk a))
      + C (-1904 : ℚ) * (X ^ 5 * dn 2 (PowerSeries.mk a))
      + C (-3392 : ℚ) * (X ^ 6 * dn 2 (PowerSeries.mk a))
      + C (3264 : ℚ) * (X ^ 1 * dn 1 (PowerSeries.mk a))
      + C (-47305 : ℚ) * (X ^ 2 * dn 1 (PowerSeries.mk a))
      + C (263666 : ℚ) * (X ^ 3 * dn 1 (PowerSeries.mk a))
      + C (-641008 : ℚ) * (X ^ 4 * dn 1 (PowerSeries.mk a))
      + C (537312 : ℚ) * (X ^ 5 * dn 1 (PowerSeries.mk a))
      + C (3314 : ℚ) * (X ^ 0 * dn 0 (PowerSeries.mk a))
      + C (-47255 : ℚ) * (X ^ 1 * dn 0 (PowerSeries.mk a))
      + C (234978 : ℚ) * (X ^ 2 * dn 0 (PowerSeries.mk a))
      + C (-493968 : ℚ) * (X ^ 3 * dn 0 (PowerSeries.mk a))
      + C (271200 : ℚ) * (X ^ 4 * dn 0 (PowerSeries.mk a))
      - (C (12956 : ℚ) * X ^ 3 + C (67800 : ℚ) * X ^ 4) = 0 := by
  have h := hT
  simp only [dn0, dn1, dn2, dn3]
  simp only [map_ofNat, map_neg, map_one]
  linear_combination h


lemma hrec (N : ℕ) :
    (-25 * ((N : ℚ) + 7) ^ 2 + 3289 * ((N : ℚ) + 7) + 3314) * a (N + 7)
      + (-25 * ((N : ℚ) + 7) ^ 2 - 47230 * ((N : ℚ) + 7)) * a (N + 6)
      + (1188 * ((N : ℚ) + 7) ^ 2 + 257726 * ((N : ℚ) + 7) - 285226) * a (N + 5)
      + (-1904 * ((N : ℚ) + 7) ^ 2 - 627680 * ((N : ℚ) + 7) + 1406208) * a (N + 4)
      + (-3392 * ((N : ℚ) + 7) ^ 2 + 567840 * ((N : ℚ) + 7) - 1945888) * a (N + 3) = 0 := by
  have h := congrArg (coeff (N + 7)) hTC
  have e0_2 := coeff_term a 0 2 2 (N + 7) rfl (by omega)
  have e1_2 := coeff_term a 1 2 3 (N + 7) rfl (by omega)
  have e2_2 := coeff_term a 2 2 4 (N + 7) rfl (by omega)
  have e3_2 := coeff_term a 3 2 5 (N + 7) rfl (by omega)
  have e4_2 := coeff_term a 4 2 6 (N + 7) rfl (by omega)
  have e0_1 := coeff_term a 0 1 1 (N + 7) rfl (by omega)
  have e1_1 := coeff_term a 1 1 2 (N + 7) rfl (by omega)
  have e2_1 := coeff_term a 2 1 3 (N + 7) rfl (by omega)
  have e3_1 := coeff_term a 3 1 4 (N + 7) rfl (by omega)
  have e4_1 := coeff_term a 4 1 5 (N + 7) rfl (by omega)
  have e0_0 := coeff_term a 0 0 0 (N + 7) rfl (by omega)
  have e1_0 := coeff_term a 1 0 1 (N + 7) rfl (by omega)
  have e2_0 := coeff_term a 2 0 2 (N + 7) rfl (by omega)
  have e3_0 := coeff_term a 3 0 3 (N + 7) rfl (by omega)
  have e4_0 := coeff_term a 4 0 4 (N + 7) rfl (by omega)
  have s3 : coeff (N + 7) (X ^ 3 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s4 : coeff (N + 7) (X ^ 4 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have t1 : N + 7 - 1 = N + 6 := by omega
  have t2 : N + 7 - 2 = N + 5 := by omega
  have t3 : N + 7 - 3 = N + 4 := by omega
  have t4 : N + 7 - 4 = N + 3 := by omega
  simp only [LinearMap.map_add, LinearMap.map_sub, coeff_C_mul, e0_2, e1_2, e2_2, e3_2, e4_2, e0_1, e1_1, e2_1, e3_1, e4_1, e0_0, e1_0, e2_0, e3_0, e4_0, s3, s4, LinearMap.map_zero,
    mul_zero, sub_zero, add_zero] at h
  simp only [t1, t2, t3, t4, Nat.sub_zero, df1, df2, df3, Nat.descFactorial_zero, Nat.cast_one,
    mul_one] at h
  push_cast at h
  linear_combination h

end OMA.P217711

theorem OMA.solution : type_of% @OMA.S_oeis_a217711.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 7 := ⟨n - 7, by omega⟩
  have h := OMA.P217711.hrec N
  have t1 : N + 7 - 1 = N + 6 := by omega
  have t2 : N + 7 - 2 = N + 5 := by omega
  have t3 : N + 7 - 3 = N + 4 := by omega
  have t4 : N + 7 - 4 = N + 3 := by omega
  simp only [t1, t2, t3, t4]
  push_cast
  linear_combination h
