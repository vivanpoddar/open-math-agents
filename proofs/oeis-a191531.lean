import OMAStatements.S_oeis_a191531
import Mathlib

namespace OMA.P191531

open PowerSeries OMA.S_oeis_a191531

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
noncomputable def F : PowerSeries ℚ := ((-1 + 2 * X) + (1 - X) * S) * (1 - 4 * X + 5 * X ^ 2 - 2 * X ^ 3 : PowerSeries ℚ)⁻¹

lemma hD0 : constantCoeff (1 - 4 * X + 5 * X ^ 2 - 2 * X ^ 3 : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hF : (1 - 4 * X + 5 * X ^ 2 - 2 * X ^ 3) * F = (-1 + 2 * X) + (1 - X) * S := by
  unfold F
  rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ hD0, mul_one]

lemma a_eq (j : ℕ) : a j = coeff j F := by
  unfold a F
  congr 1
  try ring


lemma hGF : G = F := by
  ext j
  rw [G, coeff_mk, a_eq]

lemma hG : (1 - 4 * X + 5 * X ^ 2 - 2 * X ^ 3) * G = (-1 + 2 * X) + (1 - X) * S := by
  rw [hGF]
  exact hF

lemma dP : derivative ℚ (-1 + 2 * X : PowerSeries ℚ) = 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dQ : derivative ℚ (1 - X : PowerSeries ℚ) = -1 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dDl : derivative ℚ (1 - 4 * X ^ 2 : PowerSeries ℚ) = -8 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dD : derivative ℚ ((1 - 4 * X + 5 * X ^ 2 - 2 * X ^ 3) : PowerSeries ℚ) = -4 + 10 * X - 6 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring


lemma hE0 : (2 - 10 * X + 10 * X ^ 2 + 26 * X ^ 3 - 68 * X ^ 4 + 56 * X ^ 5 - 16 * X ^ 6) * derivative ℚ G + (-6 + 28 * X - 38 * X ^ 2 + 32 * X ^ 4 - 16 * X ^ 5) * G = 2 - 8 * X + 16 * X ^ 2 - 16 * X ^ 3 := by
  have h := ode S R ((1 - 4 * X + 5 * X ^ 2 - 2 * X ^ 3)) (-1 + 2 * X) (1 - X) G hS hG
  rw [dP, dQ, dD] at h
  unfold R at h
  rw [dDl] at h
  linear_combination h

lemma hE1 : (2 - 10 * X + 10 * X ^ 2 + 26 * X ^ 3 - 68 * X ^ 4 + 56 * X ^ 5 - 16 * X ^ 6) * derivative ℚ (derivative ℚ G) + (-16 + 48 * X + 40 * X ^ 2 - 272 * X ^ 3 + 312 * X ^ 4 - 112 * X ^ 5) * derivative ℚ G + (28 - 76 * X + 128 * X ^ 3 - 80 * X ^ 4) * G
    = -8 + 32 * X - 48 * X ^ 2 := by
  have h := congrArg (derivative ℚ) hE0
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero] at h
  push_cast at h
  linear_combination h


lemma hu : (2 - 10 * X + 10 * X ^ 2 + 26 * X ^ 3 - 68 * X ^ 4 + 56 * X ^ 5 - 16 * X ^ 6 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma hT : (X ^ 2 - 2 * X ^ 3 - 3 * X ^ 4 + 8 * X ^ 5 - 4 * X ^ 6) * derivative ℚ (derivative ℚ G) + (-2 * X - 2 * X ^ 2 + 6 * X ^ 3 + 14 * X ^ 4 - 16 * X ^ 5) * derivative ℚ G + (6 * X - 2 * X ^ 2 - 2 * X ^ 3 - 8 * X ^ 4) * G - (-2 * X) = 0 := by
  have hc : (X ^ 0 * (2 - 10 * X + 10 * X ^ 2 + 26 * X ^ 3 - 68 * X ^ 4 + 56 * X ^ 5 - 16 * X ^ 6) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu
  have hm : (X ^ 0 * (2 - 10 * X + 10 * X ^ 2 + 26 * X ^ 3 - 68 * X ^ 4 + 56 * X ^ 5 - 16 * X ^ 6)) ^ 2 * ((X ^ 2 - 2 * X ^ 3 - 3 * X ^ 4 + 8 * X ^ 5 - 4 * X ^ 6) * derivative ℚ (derivative ℚ G) + (-2 * X - 2 * X ^ 2 + 6 * X ^ 3 + 14 * X ^ 4 - 16 * X ^ 5) * derivative ℚ G + (6 * X - 2 * X ^ 2 - 2 * X ^ 3 - 8 * X ^ 4) * G - (-2 * X)) = 0 := by
    linear_combination (-4 * X + 32 * X ^ 2 - 68 * X ^ 3 - 96 * X ^ 4 + 596 * X ^ 5 - 704 * X ^ 6 - 492 * X ^ 7 + 2048 * X ^ 8 - 2144 * X ^ 9 + 1024 * X ^ 10 - 192 * X ^ 11) * hE0 + (2 * X ^ 2 - 14 * X ^ 3 + 24 * X ^ 4 + 52 * X ^ 5 - 238 * X ^ 6 + 234 * X ^ 7 + 244 * X ^ 8 - 784 * X ^ 9 + 768 * X ^ 10 - 352 * X ^ 11 + 64 * X ^ 12) * hE1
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


lemma hTC : C (1 : ℚ) * (X ^ 2 * dn 2 (PowerSeries.mk a))
      + C (-2 : ℚ) * (X ^ 3 * dn 2 (PowerSeries.mk a))
      + C (-3 : ℚ) * (X ^ 4 * dn 2 (PowerSeries.mk a))
      + C (8 : ℚ) * (X ^ 5 * dn 2 (PowerSeries.mk a))
      + C (-4 : ℚ) * (X ^ 6 * dn 2 (PowerSeries.mk a))
      + C (-2 : ℚ) * (X ^ 1 * dn 1 (PowerSeries.mk a))
      + C (-2 : ℚ) * (X ^ 2 * dn 1 (PowerSeries.mk a))
      + C (6 : ℚ) * (X ^ 3 * dn 1 (PowerSeries.mk a))
      + C (14 : ℚ) * (X ^ 4 * dn 1 (PowerSeries.mk a))
      + C (-16 : ℚ) * (X ^ 5 * dn 1 (PowerSeries.mk a))
      + C (6 : ℚ) * (X ^ 1 * dn 0 (PowerSeries.mk a))
      + C (-2 : ℚ) * (X ^ 2 * dn 0 (PowerSeries.mk a))
      + C (-2 : ℚ) * (X ^ 3 * dn 0 (PowerSeries.mk a))
      + C (-8 : ℚ) * (X ^ 4 * dn 0 (PowerSeries.mk a))
      - (C (-2 : ℚ) * X ^ 1) = 0 := by
  have h := hT
  simp only [dn0, dn1, dn2, dn3]
  simp only [map_ofNat, map_neg, map_one]
  linear_combination h


lemma hrec (N : ℕ) :
    (((N : ℚ) + 4) ^ 2 - 3 * ((N : ℚ) + 4)) * a (N + 4)
      + (-2 * ((N : ℚ) + 4) ^ 2 + 4 * ((N : ℚ) + 4) + 4) * a (N + 3)
      + (-3 * ((N : ℚ) + 4) ^ 2 + 21 * ((N : ℚ) + 4) - 32) * a (N + 2)
      + (8 * ((N : ℚ) + 4) ^ 2 - 42 * ((N : ℚ) + 4) + 52) * a (N + 1)
      + (-4 * ((N : ℚ) + 4) ^ 2 + 20 * ((N : ℚ) + 4) - 24) * a N = 0 := by
  have h := congrArg (coeff (N + 4)) hTC
  have e0_2 := coeff_term a 0 2 2 (N + 4) rfl (by omega)
  have e1_2 := coeff_term a 1 2 3 (N + 4) rfl (by omega)
  have e2_2 := coeff_term a 2 2 4 (N + 4) rfl (by omega)
  have e3_2 := coeff_term a 3 2 5 (N + 4) rfl (by omega)
  have e4_2 := coeff_term a 4 2 6 (N + 4) rfl (by omega)
  have e0_1 := coeff_term a 0 1 1 (N + 4) rfl (by omega)
  have e1_1 := coeff_term a 1 1 2 (N + 4) rfl (by omega)
  have e2_1 := coeff_term a 2 1 3 (N + 4) rfl (by omega)
  have e3_1 := coeff_term a 3 1 4 (N + 4) rfl (by omega)
  have e4_1 := coeff_term a 4 1 5 (N + 4) rfl (by omega)
  have e1_0 := coeff_term a 1 0 1 (N + 4) rfl (by omega)
  have e2_0 := coeff_term a 2 0 2 (N + 4) rfl (by omega)
  have e3_0 := coeff_term a 3 0 3 (N + 4) rfl (by omega)
  have e4_0 := coeff_term a 4 0 4 (N + 4) rfl (by omega)
  have s1 : coeff (N + 4) (X ^ 1 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have t1 : N + 4 - 1 = N + 3 := by omega
  have t2 : N + 4 - 2 = N + 2 := by omega
  have t3 : N + 4 - 3 = N + 1 := by omega
  have t4 : N + 4 - 4 = N := by omega
  simp only [LinearMap.map_add, LinearMap.map_sub, coeff_C_mul, e0_2, e1_2, e2_2, e3_2, e4_2, e0_1, e1_1, e2_1, e3_1, e4_1, e1_0, e2_0, e3_0, e4_0, s1, LinearMap.map_zero,
    mul_zero, sub_zero, add_zero] at h
  simp only [t1, t2, t3, t4, Nat.sub_zero, df1, df2, df3, Nat.descFactorial_zero, Nat.cast_one,
    mul_one] at h
  push_cast at h
  linear_combination h

end OMA.P191531

theorem OMA.solution : type_of% @OMA.S_oeis_a191531.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 4 := ⟨n - 4, by omega⟩
  have h := OMA.P191531.hrec N
  have t1 : N + 4 - 1 = N + 3 := by omega
  have t2 : N + 4 - 2 = N + 2 := by omega
  have t3 : N + 4 - 3 = N + 1 := by omega
  have t4 : N + 4 - 4 = N := by omega
  simp only [t1, t2, t3, t4]
  push_cast
  linear_combination h
