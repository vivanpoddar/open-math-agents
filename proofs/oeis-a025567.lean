import OMAStatements.S_oeis_a025567
import Mathlib

namespace OMA.P025567

open PowerSeries OMA.S_oeis_a025567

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
noncomputable def F : PowerSeries ℚ := ((-1 + 3 * X + X ^ 2 - 3 * X ^ 3) + (1 - 2 * X - X ^ 2) * S) * (2 - 6 * X : PowerSeries ℚ)⁻¹

lemma hD0 : constantCoeff (2 - 6 * X : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hF : (2 - 6 * X) * F = (-1 + 3 * X + X ^ 2 - 3 * X ^ 3) + (1 - 2 * X - X ^ 2) * S := by
  unfold F
  rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ hD0, mul_one]

lemma a_eq (j : ℕ) : a j = coeff (j + 3) F := by
  unfold a F
  congr 1
  try ring


lemma hconj : constantCoeff ((-1 + 3 * X + X ^ 2 - 3 * X ^ 3) - (1 - 2 * X - X ^ 2) * S : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hFX : F = X ^ 3 * ((-4 * X + 8 * X ^ 2 + 12 * X ^ 3) * ((-1 + 3 * X + X ^ 2 - 3 * X ^ 3) - (1 - 2 * X - X ^ 2) * S : PowerSeries ℚ)⁻¹ * (2 - 6 * X : PowerSeries ℚ)⁻¹) := by
  have h1 := PowerSeries.mul_inv_cancel _ hconj
  have h2 := hS
  unfold F
  unfold R at h2
  have key : ((-1 + 3 * X + X ^ 2 - 3 * X ^ 3) + (1 - 2 * X - X ^ 2) * S) = X ^ 3 * ((-4 * X + 8 * X ^ 2 + 12 * X ^ 3) * ((-1 + 3 * X + X ^ 2 - 3 * X ^ 3) - (1 - 2 * X - X ^ 2) * S : PowerSeries ℚ)⁻¹) := by
    linear_combination (-((-1 + 3 * X + X ^ 2 - 3 * X ^ 3) + (1 - 2 * X - X ^ 2) * S)) * h1
      + (-((1 - 2 * X - X ^ 2 : PowerSeries ℚ) ^ 2) * ((-1 + 3 * X + X ^ 2 - 3 * X ^ 3) - (1 - 2 * X - X ^ 2) * S : PowerSeries ℚ)⁻¹) * h2
  rw [key]
  ring

lemma hGF : X ^ 3 * G = F := by
  ext j
  rw [hFX, coeff_X_pow_mul', coeff_X_pow_mul']
  by_cases hj : 3 ≤ j
  · rw [if_pos hj, if_pos hj, G, coeff_mk, a_eq, hFX]
    have e : j - 3 + 3 = j := by omega
    rw [e, coeff_X_pow_mul', if_pos hj]
  · rw [if_neg hj, if_neg hj]

lemma hG : X ^ 3 * (2 - 6 * X) * G = (-1 + 3 * X + X ^ 2 - 3 * X ^ 3) + (1 - 2 * X - X ^ 2) * S := by
  have e : X ^ 3 * (2 - 6 * X) * G = (2 - 6 * X) * (X ^ 3 * G) := by ring
  rw [e, hGF]
  exact hF

lemma dP : derivative ℚ (-1 + 3 * X + X ^ 2 - 3 * X ^ 3 : PowerSeries ℚ) = 3 + 2 * X - 9 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dQ : derivative ℚ (1 - 2 * X - X ^ 2 : PowerSeries ℚ) = -2 - 2 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dDl : derivative ℚ (1 - 2 * X - 3 * X ^ 2 : PowerSeries ℚ) = -2 - 6 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dD : derivative ℚ (X ^ 3 * (2 - 6 * X) : PowerSeries ℚ) = 6 * X ^ 2 - 24 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring


lemma hE0 : (4 * X ^ 3 - 28 * X ^ 4 + 48 * X ^ 5 + 32 * X ^ 6 - 84 * X ^ 7 - 36 * X ^ 8) * derivative ℚ G + (12 * X ^ 2 - 84 * X ^ 3 + 152 * X ^ 4 + 40 * X ^ 5 - 180 * X ^ 6 - 36 * X ^ 7) * G = 16 * X ^ 3 - 32 * X ^ 4 - 48 * X ^ 5 := by
  have h := ode S R (X ^ 3 * (2 - 6 * X)) (-1 + 3 * X + X ^ 2 - 3 * X ^ 3) (1 - 2 * X - X ^ 2) G hS hG
  rw [dP, dQ, dD] at h
  unfold R at h
  rw [dDl] at h
  linear_combination h


lemma hu : (4 - 28 * X + 48 * X ^ 2 + 32 * X ^ 3 - 84 * X ^ 4 - 36 * X ^ 5 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma hT : (X - 4 * X ^ 2 + 8 * X ^ 4 + 3 * X ^ 5) * derivative ℚ G + (3 - 12 * X + 2 * X ^ 2 + 16 * X ^ 3 + 3 * X ^ 4) * G - (4 * X + 4 * X ^ 2) = 0 := by
  have hc : (X ^ 3 * (4 - 28 * X + 48 * X ^ 2 + 32 * X ^ 3 - 84 * X ^ 4 - 36 * X ^ 5) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu
  have hm : (X ^ 3 * (4 - 28 * X + 48 * X ^ 2 + 32 * X ^ 3 - 84 * X ^ 4 - 36 * X ^ 5)) ^ 1 * ((X - 4 * X ^ 2 + 8 * X ^ 4 + 3 * X ^ 5) * derivative ℚ G + (3 - 12 * X + 2 * X ^ 2 + 16 * X ^ 3 + 3 * X ^ 4) * G - (4 * X + 4 * X ^ 2)) = 0 := by
    linear_combination (X - 4 * X ^ 2 + 8 * X ^ 4 + 3 * X ^ 5) * hE0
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


lemma hTC : C (1 : ℚ) * (X ^ 1 * dn 1 (PowerSeries.mk a))
      + C (-4 : ℚ) * (X ^ 2 * dn 1 (PowerSeries.mk a))
      + C (8 : ℚ) * (X ^ 4 * dn 1 (PowerSeries.mk a))
      + C (3 : ℚ) * (X ^ 5 * dn 1 (PowerSeries.mk a))
      + C (3 : ℚ) * (X ^ 0 * dn 0 (PowerSeries.mk a))
      + C (-12 : ℚ) * (X ^ 1 * dn 0 (PowerSeries.mk a))
      + C (2 : ℚ) * (X ^ 2 * dn 0 (PowerSeries.mk a))
      + C (16 : ℚ) * (X ^ 3 * dn 0 (PowerSeries.mk a))
      + C (3 : ℚ) * (X ^ 4 * dn 0 (PowerSeries.mk a))
      - (C (4 : ℚ) * X ^ 1 + C (4 : ℚ) * X ^ 2) = 0 := by
  have h := hT
  simp only [dn0, dn1, dn2, dn3]
  simp only [map_ofNat, map_neg, map_one]
  linear_combination h


lemma hrec (N : ℕ) :
    (((N : ℚ) + 5) + 3) * a (N + 5) + (-4 * ((N : ℚ) + 5) - 8) * a (N + 4) + (2) * a (N + 3)
      + (8 * ((N : ℚ) + 5) - 8) * a (N + 2) + (3 * ((N : ℚ) + 5) - 9) * a (N + 1) = 0 := by
  have h := congrArg (coeff (N + 5)) hTC
  have e0_1 := coeff_term a 0 1 1 (N + 5) rfl (by omega)
  have e1_1 := coeff_term a 1 1 2 (N + 5) rfl (by omega)
  have e3_1 := coeff_term a 3 1 4 (N + 5) rfl (by omega)
  have e4_1 := coeff_term a 4 1 5 (N + 5) rfl (by omega)
  have e0_0 := coeff_term a 0 0 0 (N + 5) rfl (by omega)
  have e1_0 := coeff_term a 1 0 1 (N + 5) rfl (by omega)
  have e2_0 := coeff_term a 2 0 2 (N + 5) rfl (by omega)
  have e3_0 := coeff_term a 3 0 3 (N + 5) rfl (by omega)
  have e4_0 := coeff_term a 4 0 4 (N + 5) rfl (by omega)
  have s1 : coeff (N + 5) (X ^ 1 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s2 : coeff (N + 5) (X ^ 2 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have t1 : N + 5 - 1 = N + 4 := by omega
  have t2 : N + 5 - 2 = N + 3 := by omega
  have t3 : N + 5 - 3 = N + 2 := by omega
  have t4 : N + 5 - 4 = N + 1 := by omega
  simp only [LinearMap.map_add, LinearMap.map_sub, coeff_C_mul, e0_1, e1_1, e3_1, e4_1, e0_0, e1_0, e2_0, e3_0, e4_0, s1, s2, LinearMap.map_zero,
    mul_zero, sub_zero, add_zero] at h
  simp only [t1, t2, t3, t4, Nat.sub_zero, df1, df2, df3, Nat.descFactorial_zero, Nat.cast_one,
    mul_one] at h
  push_cast at h
  linear_combination h

end OMA.P025567

theorem OMA.solution : type_of% @OMA.S_oeis_a025567.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 5 := ⟨n - 5, by omega⟩
  have h := OMA.P025567.hrec N
  have t1 : N + 5 - 1 = N + 4 := by omega
  have t2 : N + 5 - 2 = N + 3 := by omega
  have t3 : N + 5 - 3 = N + 2 := by omega
  have t4 : N + 5 - 4 = N + 1 := by omega
  simp only [t1, t2, t3, t4]
  push_cast
  linear_combination h
