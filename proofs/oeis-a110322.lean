import OMAStatements.S_oeis_a110322
import Mathlib

namespace OMA.P110322

open PowerSeries OMA.S_oeis_a110322

lemma dOfNat (m : ℕ) [m.AtLeastTwo] : derivative ℚ (ofNat(m) : PowerSeries ℚ) = 0 := by
  rw [← Nat.cast_ofNat (R := PowerSeries ℚ)]
  exact Derivation.map_natCast _ _

lemma hUd : constantCoeff (1 : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X]
  norm_num

lemma hU : (1) * U = X := by
  unfold U
  ring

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

lemma dUn : derivative ℚ (X : PowerSeries ℚ) = 1 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dUd : derivative ℚ (1 : PowerSeries ℚ) = 0 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dU : (1) * derivative ℚ U = 1 := by
  have h := congrArg (derivative ℚ) hU
  rw [Derivation.leibniz, dUn] at h
  simp only [smul_eq_mul] at h
  rw [dUd] at h
  have h0 := hU
  linear_combination (1) * h - (0) * h0

lemma hX : (1) * derivative ℚ W = (1) * W := by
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
noncomputable def F : PowerSeries ℚ := ((1) * W + (0)) * (1 - X - 2 * X ^ 2 : PowerSeries ℚ)⁻¹

/-- The coefficients of F. -/
noncomputable def ee (n : ℕ) : ℚ := coeff n F

noncomputable def G : PowerSeries ℚ := PowerSeries.mk ee

lemma a_eq (j : ℕ) : a j = (j.factorial : ℚ) * ee j := rfl

lemma hD0 : constantCoeff (1 - X - 2 * X ^ 2 : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X]
  norm_num

lemma hGF : G = F := by
  ext j
  rw [G, coeff_mk, ee]

lemma hG : (1 - X - 2 * X ^ 2) * G = (1) * W + (0) := by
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

lemma dD : derivative ℚ (1 - X - 2 * X ^ 2 : PowerSeries ℚ) = -1 - 4 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma hE0 : (1 - X - 2 * X ^ 2) * derivative ℚ G + (-2 - 3 * X + 2 * X ^ 2) * G = 0 := by
  have h := ode W (1) (1) (1 - X - 2 * X ^ 2) (1) (0) G hX hG
  simp only [dP, dR, dD] at h
  linear_combination h

lemma hE1 : (1 - X - 2 * X ^ 2) * derivative ℚ (derivative ℚ G) + (-3 - 7 * X + 2 * X ^ 2) * derivative ℚ G + (-3 + 4 * X) * G
    = 0 := by
  have h := congrArg (derivative ℚ) hE0
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero] at h
  push_cast at h
  linear_combination h

lemma hE2 : (1 - X - 2 * X ^ 2) * derivative ℚ (derivative ℚ (derivative ℚ G)) + (-4 - 11 * X + 2 * X ^ 2) * derivative ℚ (derivative ℚ G) + (-10 + 8 * X) * derivative ℚ G + (4) * G
    = 0 := by
  have h := congrArg (derivative ℚ) hE1
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero] at h
  push_cast at h
  linear_combination h


lemma hu : (1 - X - 2 * X ^ 2 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma hT : (X ^ 3 - X ^ 4 - 2 * X ^ 5) * derivative ℚ (derivative ℚ (derivative ℚ G)) + (-4 * X ^ 3 - 11 * X ^ 4 + 2 * X ^ 5) * derivative ℚ (derivative ℚ G) + (-10 * X ^ 3 + 8 * X ^ 4) * derivative ℚ G + (4 * X ^ 3) * G - (0) = 0 := by
  have hc : (X ^ 0 * (1 - X - 2 * X ^ 2) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu
  have hm : (X ^ 0 * (1 - X - 2 * X ^ 2)) ^ 3 * ((X ^ 3 - X ^ 4 - 2 * X ^ 5) * derivative ℚ (derivative ℚ (derivative ℚ G)) + (-4 * X ^ 3 - 11 * X ^ 4 + 2 * X ^ 5) * derivative ℚ (derivative ℚ G) + (-10 * X ^ 3 + 8 * X ^ 4) * derivative ℚ G + (4 * X ^ 3) * G - (0)) = 0 := by
    linear_combination (X ^ 3 - 3 * X ^ 4 - 3 * X ^ 5 + 11 * X ^ 6 + 6 * X ^ 7 - 12 * X ^ 8 - 8 * X ^ 9) * hE2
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


lemma hTC : C (1 : ℚ) * (X ^ 3 * dn 3 (PowerSeries.mk ee))
      + C (-1 : ℚ) * (X ^ 4 * dn 3 (PowerSeries.mk ee))
      + C (-2 : ℚ) * (X ^ 5 * dn 3 (PowerSeries.mk ee))
      + C (-4 : ℚ) * (X ^ 3 * dn 2 (PowerSeries.mk ee))
      + C (-11 : ℚ) * (X ^ 4 * dn 2 (PowerSeries.mk ee))
      + C (2 : ℚ) * (X ^ 5 * dn 2 (PowerSeries.mk ee))
      + C (-10 : ℚ) * (X ^ 3 * dn 1 (PowerSeries.mk ee))
      + C (8 : ℚ) * (X ^ 4 * dn 1 (PowerSeries.mk ee))
      + C (4 : ℚ) * (X ^ 3 * dn 0 (PowerSeries.mk ee)) = 0 := by
  have h := hT
  simp only [dn0, dn1, dn2, dn3, dn4, dn5]
  simp only [map_ofNat, map_neg, map_one]
  linear_combination h


lemma hrec (N : ℕ) :
    (((N : ℚ) + 3) ^ 3 - 3 * ((N : ℚ) + 3) ^ 2 + 2 * ((N : ℚ) + 3)) * ee (N + 3)
      + (-((N : ℚ) + 3) ^ 3 + 2 * ((N : ℚ) + 3) ^ 2 + ((N : ℚ) + 3) - 2) * ee (N + 2)
      + (-2 * ((N : ℚ) + 3) ^ 3 + 7 * ((N : ℚ) + 3) ^ 2 - 7 * ((N : ℚ) + 3) + 2) * ee (N + 1)
      + (2 * ((N : ℚ) + 3) ^ 2 - 6 * ((N : ℚ) + 3) + 4) * ee N = 0 := by
  have h := congrArg (coeff (N + 3)) hTC
  have e0_3 := coeff_term ee 0 3 3 (N + 3) rfl (by omega)
  have e1_3 := coeff_term ee 1 3 4 (N + 3) rfl (by omega)
  have e2_3 := coeff_term ee 2 3 5 (N + 3) rfl (by omega)
  have e1_2 := coeff_term ee 1 2 3 (N + 3) rfl (by omega)
  have e2_2 := coeff_term ee 2 2 4 (N + 3) rfl (by omega)
  have e3_2 := coeff_term ee 3 2 5 (N + 3) rfl (by omega)
  have e2_1 := coeff_term ee 2 1 3 (N + 3) rfl (by omega)
  have e3_1 := coeff_term ee 3 1 4 (N + 3) rfl (by omega)
  have e3_0 := coeff_term ee 3 0 3 (N + 3) rfl (by omega)
  have t1 : N + 3 - 1 = N + 2 := by omega
  have t2 : N + 3 - 2 = N + 1 := by omega
  have t3 : N + 3 - 3 = N := by omega
  simp only [LinearMap.map_add, LinearMap.map_sub, coeff_C_mul, e0_3, e1_3, e2_3, e1_2, e2_2, e3_2, e2_1, e3_1, e3_0, LinearMap.map_zero,
    mul_zero, sub_zero, add_zero] at h
  simp only [t1, t2, t3, Nat.sub_zero, df1, df2, df3, df4, df5, Nat.descFactorial_zero, Nat.cast_one,
    mul_one] at h
  push_cast at h
  linear_combination h


end OMA.P110322

theorem OMA.solution : type_of% @OMA.S_oeis_a110322.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 3 := ⟨n - 3, by omega⟩
  have h := OMA.P110322.hrec N
  have t1 : N + 3 - 1 = N + 2 := by omega
  have t2 : N + 3 - 2 = N + 1 := by omega
  have t3 : N + 3 - 3 = N := by omega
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
  simp only [t1, t2, t3, OMA.P110322.a_eq]
  simp only [f2, f1, f0]
  push_cast
  linear_combination (((N).factorial : ℚ)) * h
