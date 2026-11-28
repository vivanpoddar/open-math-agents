import OMAStatements.S_oeis_a279014
import Mathlib

namespace OMA.P279014

open PowerSeries OMA.S_oeis_a279014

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
noncomputable def F : PowerSeries ℚ := ((1 - 6 * X + 7 * X ^ 2 + 4 * X ^ 3) + (1 - 4 * X + X ^ 2) * S) * (2 - 16 * X + 30 * X ^ 2 + 8 * X ^ 3 : PowerSeries ℚ)⁻¹

lemma hD0 : constantCoeff (2 - 16 * X + 30 * X ^ 2 + 8 * X ^ 3 : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hF : (2 - 16 * X + 30 * X ^ 2 + 8 * X ^ 3) * F = (1 - 6 * X + 7 * X ^ 2 + 4 * X ^ 3) + (1 - 4 * X + X ^ 2) * S := by
  unfold F
  rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ hD0, mul_one]

lemma a_eq (j : ℕ) : a j = coeff j F := by
  unfold a F
  congr 1
  try ring


lemma hGF : G = F := by
  ext j
  rw [G, coeff_mk, a_eq]

lemma hG : (2 - 16 * X + 30 * X ^ 2 + 8 * X ^ 3) * G = (1 - 6 * X + 7 * X ^ 2 + 4 * X ^ 3) + (1 - 4 * X + X ^ 2) * S := by
  rw [hGF]
  exact hF

lemma dP : derivative ℚ (1 - 6 * X + 7 * X ^ 2 + 4 * X ^ 3 : PowerSeries ℚ) = -6 + 14 * X + 12 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dQ : derivative ℚ (1 - 4 * X + X ^ 2 : PowerSeries ℚ) = -4 + 2 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dDl : derivative ℚ (1 - 4 * X : PowerSeries ℚ) = -4 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dD : derivative ℚ ((2 - 16 * X + 30 * X ^ 2 + 8 * X ^ 3) : PowerSeries ℚ) = -16 + 60 * X + 24 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring


lemma hE0 : (4 - 64 * X + 384 * X ^ 2 - 1024 * X ^ 3 + 1020 * X ^ 4 + 32 * X ^ 5 - 64 * X ^ 6) * derivative ℚ G + (-8 + 80 * X - 224 * X ^ 2 + 520 * X ^ 4 - 32 * X ^ 5) * G = 12 * X ^ 2 - 104 * X ^ 3 + 228 * X ^ 4 - 16 * X ^ 5 := by
  have h := ode S R ((2 - 16 * X + 30 * X ^ 2 + 8 * X ^ 3)) (1 - 6 * X + 7 * X ^ 2 + 4 * X ^ 3) (1 - 4 * X + X ^ 2) G hS hG
  rw [dP, dQ, dD] at h
  unfold R at h
  rw [dDl] at h
  linear_combination h

lemma hE1 : (4 - 64 * X + 384 * X ^ 2 - 1024 * X ^ 3 + 1020 * X ^ 4 + 32 * X ^ 5 - 64 * X ^ 6) * derivative ℚ (derivative ℚ G) + (-72 + 848 * X - 3296 * X ^ 2 + 4080 * X ^ 3 + 680 * X ^ 4 - 416 * X ^ 5) * derivative ℚ G + (80 - 448 * X + 2080 * X ^ 3 - 160 * X ^ 4) * G
    = 24 * X - 312 * X ^ 2 + 912 * X ^ 3 - 80 * X ^ 4 := by
  have h := congrArg (derivative ℚ) hE0
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero] at h
  push_cast at h
  linear_combination h


lemma hu : (4 - 64 * X + 384 * X ^ 2 - 1024 * X ^ 3 + 1020 * X ^ 4 + 32 * X ^ 5 - 64 * X ^ 6 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma hT : (3 * X ^ 2 + 3 * X ^ 3 - 171 * X ^ 4 + 417 * X ^ 5 + 108 * X ^ 6) * derivative ℚ (derivative ℚ G) + (-59 * X + 371 * X ^ 2 - 635 * X ^ 3 + 349 * X ^ 4 + 358 * X ^ 5) * derivative ℚ G + (118 * X - 82 * X ^ 2 - 406 * X ^ 3 + 98 * X ^ 4) * G - (-159 * X ^ 3 + 49 * X ^ 4) = 0 := by
  have hc : (X ^ 0 * (4 - 64 * X + 384 * X ^ 2 - 1024 * X ^ 3 + 1020 * X ^ 4 + 32 * X ^ 5 - 64 * X ^ 6) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu
  have hm : (X ^ 0 * (4 - 64 * X + 384 * X ^ 2 - 1024 * X ^ 3 + 1020 * X ^ 4 + 32 * X ^ 5 - 64 * X ^ 6)) ^ 2 * ((3 * X ^ 2 + 3 * X ^ 3 - 171 * X ^ 4 + 417 * X ^ 5 + 108 * X ^ 6) * derivative ℚ (derivative ℚ G) + (-59 * X + 371 * X ^ 2 - 635 * X ^ 3 + 349 * X ^ 4 + 358 * X ^ 5) * derivative ℚ G + (118 * X - 82 * X ^ 2 - 406 * X ^ 3 + 98 * X ^ 4) * G - (-159 * X ^ 3 + 49 * X ^ 4)) = 0 := by
    linear_combination (-236 * X + 5476 * X ^ 2 - 51268 * X ^ 3 + 239948 * X ^ 4 - 532148 * X ^ 5 + 214140 * X ^ 6 + 1127780 * X ^ 7 - 1282540 * X ^ 8 - 378368 * X ^ 9 + 89152 * X ^ 10 + 22016 * X ^ 11) * hE0 + (12 * X ^ 2 - 180 * X ^ 3 + 276 * X ^ 4 + 10692 * X ^ 5 - 91932 * X ^ 6 + 331476 * X ^ 7 - 560052 * X ^ 8 + 309084 * X ^ 9 + 134448 * X ^ 10 - 23232 * X ^ 11 - 6912 * X ^ 12) * hE1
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


lemma hTC : C (3 : ℚ) * (X ^ 2 * dn 2 (PowerSeries.mk a))
      + C (3 : ℚ) * (X ^ 3 * dn 2 (PowerSeries.mk a))
      + C (-171 : ℚ) * (X ^ 4 * dn 2 (PowerSeries.mk a))
      + C (417 : ℚ) * (X ^ 5 * dn 2 (PowerSeries.mk a))
      + C (108 : ℚ) * (X ^ 6 * dn 2 (PowerSeries.mk a))
      + C (-59 : ℚ) * (X ^ 1 * dn 1 (PowerSeries.mk a))
      + C (371 : ℚ) * (X ^ 2 * dn 1 (PowerSeries.mk a))
      + C (-635 : ℚ) * (X ^ 3 * dn 1 (PowerSeries.mk a))
      + C (349 : ℚ) * (X ^ 4 * dn 1 (PowerSeries.mk a))
      + C (358 : ℚ) * (X ^ 5 * dn 1 (PowerSeries.mk a))
      + C (118 : ℚ) * (X ^ 1 * dn 0 (PowerSeries.mk a))
      + C (-82 : ℚ) * (X ^ 2 * dn 0 (PowerSeries.mk a))
      + C (-406 : ℚ) * (X ^ 3 * dn 0 (PowerSeries.mk a))
      + C (98 : ℚ) * (X ^ 4 * dn 0 (PowerSeries.mk a))
      - (C (-159 : ℚ) * X ^ 3 + C (49 : ℚ) * X ^ 4) = 0 := by
  have h := hT
  simp only [dn0, dn1, dn2, dn3]
  simp only [map_ofNat, map_neg, map_one]
  linear_combination h


lemma hrec (N : ℕ) :
    (3 * ((N : ℚ) + 5) ^ 2 - 62 * ((N : ℚ) + 5)) * a (N + 5)
      + (3 * ((N : ℚ) + 5) ^ 2 + 362 * ((N : ℚ) + 5) - 247) * a (N + 4)
      + (-171 * ((N : ℚ) + 5) ^ 2 + 220 * ((N : ℚ) + 5) + 162) * a (N + 3)
      + (417 * ((N : ℚ) + 5) ^ 2 - 2570 * ((N : ℚ) + 5) + 3551) * a (N + 2)
      + (108 * ((N : ℚ) + 5) ^ 2 - 614 * ((N : ℚ) + 5) + 826) * a (N + 1) = 0 := by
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
  have e1_0 := coeff_term a 1 0 1 (N + 5) rfl (by omega)
  have e2_0 := coeff_term a 2 0 2 (N + 5) rfl (by omega)
  have e3_0 := coeff_term a 3 0 3 (N + 5) rfl (by omega)
  have e4_0 := coeff_term a 4 0 4 (N + 5) rfl (by omega)
  have s3 : coeff (N + 5) (X ^ 3 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s4 : coeff (N + 5) (X ^ 4 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have t1 : N + 5 - 1 = N + 4 := by omega
  have t2 : N + 5 - 2 = N + 3 := by omega
  have t3 : N + 5 - 3 = N + 2 := by omega
  have t4 : N + 5 - 4 = N + 1 := by omega
  simp only [LinearMap.map_add, LinearMap.map_sub, coeff_C_mul, e0_2, e1_2, e2_2, e3_2, e4_2, e0_1, e1_1, e2_1, e3_1, e4_1, e1_0, e2_0, e3_0, e4_0, s3, s4, LinearMap.map_zero,
    mul_zero, sub_zero, add_zero] at h
  simp only [t1, t2, t3, t4, Nat.sub_zero, df1, df2, df3, Nat.descFactorial_zero, Nat.cast_one,
    mul_one] at h
  push_cast at h
  linear_combination h

end OMA.P279014

theorem OMA.solution : type_of% @OMA.S_oeis_a279014.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 5 := ⟨n - 5, by omega⟩
  have h := OMA.P279014.hrec N
  have t1 : N + 5 - 1 = N + 4 := by omega
  have t2 : N + 5 - 2 = N + 3 := by omega
  have t3 : N + 5 - 3 = N + 2 := by omega
  have t4 : N + 5 - 4 = N + 1 := by omega
  simp only [t1, t2, t3, t4]
  push_cast
  linear_combination h
