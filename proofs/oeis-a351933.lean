import OMAStatements.S_oeis_a351933
import Mathlib

namespace OMA.P351933

open PowerSeries OMA.S_oeis_a351933

lemma dOfNat (m : ℕ) [m.AtLeastTwo] : derivative ℚ (ofNat(m) : PowerSeries ℚ) = 0 := by
  rw [← Nat.cast_ofNat (R := PowerSeries ℚ)]
  exact Derivation.map_natCast _ _

lemma hUd : constantCoeff (2 - X ^ 2 : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X]
  norm_num

lemma hU : (2 - X ^ 2) * U = 2 * X := by
  unfold U
  rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ hUd, mul_one]

lemma hU0 : constantCoeff U = 0 := by
  have h := congrArg constantCoeff hU
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h
  have hne := hUd
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at hne
  norm_num at h hne ⊢
  first
    | exact h
    | linarith
    | (rcases mul_eq_zero.mp h with h' | h'
       · exact absurd h' (by norm_num)
       · exact h')

lemma hsub : HasSubst U := HasSubst.of_constantCoeff_zero' hU0

lemma dUn : derivative ℚ (2 * X : PowerSeries ℚ) = 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dUd : derivative ℚ (2 - X ^ 2 : PowerSeries ℚ) = -2 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dU : (4 - 4 * X ^ 2 + X ^ 4) * derivative ℚ U = 4 + 2 * X ^ 2 := by
  have h := congrArg (derivative ℚ) hU
  rw [Derivation.leibniz, dUn] at h
  simp only [smul_eq_mul] at h
  rw [dUd] at h
  have h0 := hU
  linear_combination (2 - X ^ 2) * h - (-2 * X) * h0

lemma hX : (4 - 4 * X ^ 2 + X ^ 4) * derivative ℚ W = (4 + 2 * X ^ 2) * W := by
  have h1 : derivative ℚ W = W * derivative ℚ U := by
    unfold W
    rw [derivative_subst hsub, derivative_exp]
  rw [h1]
  linear_combination W * dU

/-- The first-order differential equation of a series (P X + R) / D with X' / X rational. -/
lemma ode (Y Wd Wn D P R G : PowerSeries ℚ) (hX : Wd * derivative ℚ Y = Wn * Y) (hG : D * G = P * Y + R) :
    Wd * P * D * derivative ℚ G
      + (Wd * P * derivative ℚ D - (Wd * derivative ℚ P + P * Wn) * D) * G
    = Wd * P * derivative ℚ R - (Wd * derivative ℚ P + P * Wn) * R := by
  have hG' := congrArg (derivative ℚ) hG
  simp only [map_add, Derivation.leibniz, smul_eq_mul] at hG'
  linear_combination (Wd * P) * hG' - (Wd * derivative ℚ P + P * Wn) * hG + (P ^ 2) * hX

/-- The series whose coefficients define the sequence. -/
noncomputable def F : PowerSeries ℚ := ((1) * W + (0)) * (1 : PowerSeries ℚ)⁻¹

/-- The coefficients of F. -/
noncomputable def ee (n : ℕ) : ℚ := coeff n F

noncomputable def G : PowerSeries ℚ := PowerSeries.mk ee

lemma a_eq (j : ℕ) : a j = (j.factorial : ℚ) * ee j := rfl

lemma hD0 : constantCoeff (1 : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X]
  norm_num

lemma hGF : G = F := by
  ext j
  rw [G, coeff_mk, ee]

lemma hG : (1) * G = (1) * W + (0) := by
  rw [hGF]
  unfold F
  rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ hD0, mul_one]

lemma dP : derivative ℚ (1 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dR : derivative ℚ (0 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dD : derivative ℚ (1 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma hE0 : (4 - 4 * X ^ 2 + X ^ 4) * derivative ℚ G + (-4 - 2 * X ^ 2) * G = 0 := by
  have h := ode W (4 - 4 * X ^ 2 + X ^ 4) (4 + 2 * X ^ 2) (1) (1) (0) G hX hG
  simp only [dP, dR, dD] at h
  linear_combination h

lemma hE1 : (4 - 4 * X ^ 2 + X ^ 4) * derivative ℚ (derivative ℚ G) + (-4 - 8 * X - 2 * X ^ 2 + 4 * X ^ 3) * derivative ℚ G + (-4 * X) * G
    = 0 := by
  have h := congrArg (derivative ℚ) hE0
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero] at h
  push_cast at h
  linear_combination h

lemma hE2 : (4 - 4 * X ^ 2 + X ^ 4) * derivative ℚ (derivative ℚ (derivative ℚ G)) + (-4 - 16 * X - 2 * X ^ 2 + 8 * X ^ 3) * derivative ℚ (derivative ℚ G) + (-8 - 8 * X + 12 * X ^ 2) * derivative ℚ G + (-4) * G
    = 0 := by
  have h := congrArg (derivative ℚ) hE1
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero] at h
  push_cast at h
  linear_combination h

lemma hE3 : (4 - 4 * X ^ 2 + X ^ 4) * derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))) + (-4 - 24 * X - 2 * X ^ 2 + 12 * X ^ 3) * derivative ℚ (derivative ℚ (derivative ℚ G)) + (-24 - 12 * X + 36 * X ^ 2) * derivative ℚ (derivative ℚ G) + (-12 + 24 * X) * derivative ℚ G
    = 0 := by
  have h := congrArg (derivative ℚ) hE2
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero] at h
  push_cast at h
  linear_combination h


lemma hu : (4 - 4 * X ^ 2 + X ^ 4 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma hT : (4 * X ^ 4 - 4 * X ^ 6 + X ^ 8) * derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))) + (-4 * X ^ 4 - 24 * X ^ 5 - 2 * X ^ 6 + 12 * X ^ 7) * derivative ℚ (derivative ℚ (derivative ℚ G)) + (-24 * X ^ 4 - 12 * X ^ 5 + 36 * X ^ 6) * derivative ℚ (derivative ℚ G) + (-12 * X ^ 4 + 24 * X ^ 5) * derivative ℚ G - (0) = 0 := by
  have hc : (X ^ 0 * (4 - 4 * X ^ 2 + X ^ 4) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu
  have hm : (X ^ 0 * (4 - 4 * X ^ 2 + X ^ 4)) ^ 4 * ((4 * X ^ 4 - 4 * X ^ 6 + X ^ 8) * derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))) + (-4 * X ^ 4 - 24 * X ^ 5 - 2 * X ^ 6 + 12 * X ^ 7) * derivative ℚ (derivative ℚ (derivative ℚ G)) + (-24 * X ^ 4 - 12 * X ^ 5 + 36 * X ^ 6) * derivative ℚ (derivative ℚ G) + (-12 * X ^ 4 + 24 * X ^ 5) * derivative ℚ G - (0)) = 0 := by
    linear_combination (256 * X ^ 4 - 1024 * X ^ 6 + 1792 * X ^ 8 - 1792 * X ^ 10 + 1120 * X ^ 12 - 448 * X ^ 14 + 112 * X ^ 16 - 16 * X ^ 18 + X ^ 20) * hE3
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

lemma df4 (t : ℕ) :
    (t.descFactorial 4 : ℚ) = t * ((t : ℚ) - 1) * ((t : ℚ) - 2) * ((t : ℚ) - 3) := by
  rcases t with _ | _ | _ | t
  · simp
  · simp [Nat.descFactorial]
  · simp [Nat.descFactorial]
  · rw [Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ,
      Nat.descFactorial_one]
    push_cast
    ring

lemma df5 (t : ℕ) :
    (t.descFactorial 5 : ℚ)
      = t * ((t : ℚ) - 1) * ((t : ℚ) - 2) * ((t : ℚ) - 3) * ((t : ℚ) - 4) := by
  rcases t with _ | _ | _ | _ | t
  · simp
  · simp [Nat.descFactorial]
  · simp [Nat.descFactorial]
  · simp [Nat.descFactorial]
  · rw [Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ,
      Nat.succ_descFactorial_succ, Nat.descFactorial_one]
    push_cast
    ring

lemma dn4 : dn 4 (PowerSeries.mk ee)
    = derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))) := rfl

lemma dn5 : dn 5 (PowerSeries.mk ee)
    = derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) := rfl

lemma dn0 : dn 0 (PowerSeries.mk ee) = G := rfl

lemma dn1 : dn 1 (PowerSeries.mk ee) = derivative ℚ G := rfl

lemma dn2 : dn 2 (PowerSeries.mk ee) = derivative ℚ (derivative ℚ G) := rfl

lemma dn3 : dn 3 (PowerSeries.mk ee) = derivative ℚ (derivative ℚ (derivative ℚ G)) := rfl


lemma hTC : C (4 : ℚ) * (X ^ 4 * dn 4 (PowerSeries.mk ee))
      + C (-4 : ℚ) * (X ^ 6 * dn 4 (PowerSeries.mk ee))
      + C (1 : ℚ) * (X ^ 8 * dn 4 (PowerSeries.mk ee))
      + C (-4 : ℚ) * (X ^ 4 * dn 3 (PowerSeries.mk ee))
      + C (-24 : ℚ) * (X ^ 5 * dn 3 (PowerSeries.mk ee))
      + C (-2 : ℚ) * (X ^ 6 * dn 3 (PowerSeries.mk ee))
      + C (12 : ℚ) * (X ^ 7 * dn 3 (PowerSeries.mk ee))
      + C (-24 : ℚ) * (X ^ 4 * dn 2 (PowerSeries.mk ee))
      + C (-12 : ℚ) * (X ^ 5 * dn 2 (PowerSeries.mk ee))
      + C (36 : ℚ) * (X ^ 6 * dn 2 (PowerSeries.mk ee))
      + C (-12 : ℚ) * (X ^ 4 * dn 1 (PowerSeries.mk ee))
      + C (24 : ℚ) * (X ^ 5 * dn 1 (PowerSeries.mk ee)) = 0 := by
  have h := hT
  simp only [dn0, dn1, dn2, dn3, dn4, dn5]
  simp only [map_ofNat, map_neg, map_one]
  linear_combination h


lemma hrec (N : ℕ) :
    (4 * ((N : ℚ) + 4) ^ 4 - 24 * ((N : ℚ) + 4) ^ 3 + 44 * ((N : ℚ) + 4) ^ 2 - 24 * ((N : ℚ) + 4)) * ee (N + 4)
      + (-4 * ((N : ℚ) + 4) ^ 3 + 24 * ((N : ℚ) + 4) ^ 2 - 44 * ((N : ℚ) + 4) + 24) * ee (N + 3)
      + (-4 * ((N : ℚ) + 4) ^ 4 + 32 * ((N : ℚ) + 4) ^ 3 - 92 * ((N : ℚ) + 4) ^ 2 + 112 * ((N : ℚ) + 4) - 48) * ee (N + 2)
      + (-2 * ((N : ℚ) + 4) ^ 3 + 12 * ((N : ℚ) + 4) ^ 2 - 22 * ((N : ℚ) + 4) + 12) * ee (N + 1)
      + (((N : ℚ) + 4) ^ 4 - 10 * ((N : ℚ) + 4) ^ 3 + 35 * ((N : ℚ) + 4) ^ 2 - 50 * ((N : ℚ) + 4) + 24) * ee N = 0 := by
  have h := congrArg (coeff (N + 4)) hTC
  have e0_4 := coeff_term ee 0 4 4 (N + 4) rfl (by omega)
  have e2_4 := coeff_term ee 2 4 6 (N + 4) rfl (by omega)
  have e4_4 := coeff_term ee 4 4 8 (N + 4) rfl (by omega)
  have e1_3 := coeff_term ee 1 3 4 (N + 4) rfl (by omega)
  have e2_3 := coeff_term ee 2 3 5 (N + 4) rfl (by omega)
  have e3_3 := coeff_term ee 3 3 6 (N + 4) rfl (by omega)
  have e4_3 := coeff_term ee 4 3 7 (N + 4) rfl (by omega)
  have e2_2 := coeff_term ee 2 2 4 (N + 4) rfl (by omega)
  have e3_2 := coeff_term ee 3 2 5 (N + 4) rfl (by omega)
  have e4_2 := coeff_term ee 4 2 6 (N + 4) rfl (by omega)
  have e3_1 := coeff_term ee 3 1 4 (N + 4) rfl (by omega)
  have e4_1 := coeff_term ee 4 1 5 (N + 4) rfl (by omega)
  have t1 : N + 4 - 1 = N + 3 := by omega
  have t2 : N + 4 - 2 = N + 2 := by omega
  have t3 : N + 4 - 3 = N + 1 := by omega
  have t4 : N + 4 - 4 = N := by omega
  simp only [LinearMap.map_add, LinearMap.map_sub, coeff_C_mul, e0_4, e2_4, e4_4, e1_3, e2_3, e3_3, e4_3, e2_2, e3_2, e4_2, e3_1, e4_1, LinearMap.map_zero,
    mul_zero, sub_zero, add_zero] at h
  simp only [t1, t2, t3, t4, Nat.sub_zero, df1, df2, df3, df4, df5, Nat.descFactorial_zero, Nat.cast_one,
    mul_one] at h
  push_cast at h
  linear_combination h


end OMA.P351933

theorem OMA.solution : type_of% @OMA.S_oeis_a351933.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 4 := ⟨n - 4, by omega⟩
  have h := OMA.P351933.hrec N
  have t1 : N + 4 - 1 = N + 3 := by omega
  have t2 : N + 4 - 2 = N + 2 := by omega
  have t3 : N + 4 - 3 = N + 1 := by omega
  have t4 : N + 4 - 4 = N := by omega
  have f0 : ((N + 1).factorial : ℚ) = ((N : ℚ) + 1) * ((N).factorial : ℚ) := by
    rw [show N + 1 = (N) + 1 from rfl, Nat.factorial_succ]
    push_cast
    ring
  have f1 : ((N + 2).factorial : ℚ) = ((N : ℚ) + 2) * ((N + 1).factorial : ℚ) := by
    rw [show N + 2 = (N + 1) + 1 from rfl, Nat.factorial_succ]
    push_cast
    ring
  have f2 : ((N + 3).factorial : ℚ) = ((N : ℚ) + 3) * ((N + 2).factorial : ℚ) := by
    rw [show N + 3 = (N + 2) + 1 from rfl, Nat.factorial_succ]
    push_cast
    ring
  have f3 : ((N + 4).factorial : ℚ) = ((N : ℚ) + 4) * ((N + 3).factorial : ℚ) := by
    rw [show N + 4 = (N + 3) + 1 from rfl, Nat.factorial_succ]
    push_cast
    ring
  simp only [t1, t2, t3, t4, OMA.P351933.a_eq]
  simp only [f3, f2, f1, f0]
  push_cast
  linear_combination (((N).factorial : ℚ)) * h
