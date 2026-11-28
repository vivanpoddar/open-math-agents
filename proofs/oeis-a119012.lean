import OMAStatements.S_oeis_a119012
import Mathlib

namespace OMA.P119012

open PowerSeries OMA.S_oeis_a119012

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
noncomputable def F : PowerSeries ℚ := ((-1 + 5 * X - 2 * X ^ 2 - 7 * X ^ 3 - 4 * X ^ 4) + (1 - 3 * X - 2 * X ^ 2 + X ^ 3) * S) * (8 - 24 * X - 30 * X ^ 2 - 8 * X ^ 3 : PowerSeries ℚ)⁻¹

lemma hD0 : constantCoeff (8 - 24 * X - 30 * X ^ 2 - 8 * X ^ 3 : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hF : (8 - 24 * X - 30 * X ^ 2 - 8 * X ^ 3) * F = (-1 + 5 * X - 2 * X ^ 2 - 7 * X ^ 3 - 4 * X ^ 4) + (1 - 3 * X - 2 * X ^ 2 + X ^ 3) * S := by
  unfold F
  rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ hD0, mul_one]

lemma a_eq (j : ℕ) : a j = coeff (j + 2) F := by
  unfold a F
  congr 1
  try ring


lemma hconj : constantCoeff ((-1 + 5 * X - 2 * X ^ 2 - 7 * X ^ 3 - 4 * X ^ 4) - (1 - 3 * X - 2 * X ^ 2 + X ^ 3) * S : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hFX : F = X ^ 2 * ((-16 * X ^ 3 + 48 * X ^ 4 + 60 * X ^ 5 + 16 * X ^ 6) * ((-1 + 5 * X - 2 * X ^ 2 - 7 * X ^ 3 - 4 * X ^ 4) - (1 - 3 * X - 2 * X ^ 2 + X ^ 3) * S : PowerSeries ℚ)⁻¹ * (8 - 24 * X - 30 * X ^ 2 - 8 * X ^ 3 : PowerSeries ℚ)⁻¹) := by
  have h1 := PowerSeries.mul_inv_cancel _ hconj
  have h2 := hS
  unfold F
  unfold R at h2
  have key : ((-1 + 5 * X - 2 * X ^ 2 - 7 * X ^ 3 - 4 * X ^ 4) + (1 - 3 * X - 2 * X ^ 2 + X ^ 3) * S) = X ^ 2 * ((-16 * X ^ 3 + 48 * X ^ 4 + 60 * X ^ 5 + 16 * X ^ 6) * ((-1 + 5 * X - 2 * X ^ 2 - 7 * X ^ 3 - 4 * X ^ 4) - (1 - 3 * X - 2 * X ^ 2 + X ^ 3) * S : PowerSeries ℚ)⁻¹) := by
    linear_combination (-((-1 + 5 * X - 2 * X ^ 2 - 7 * X ^ 3 - 4 * X ^ 4) + (1 - 3 * X - 2 * X ^ 2 + X ^ 3) * S)) * h1
      + (-((1 - 3 * X - 2 * X ^ 2 + X ^ 3 : PowerSeries ℚ) ^ 2) * ((-1 + 5 * X - 2 * X ^ 2 - 7 * X ^ 3 - 4 * X ^ 4) - (1 - 3 * X - 2 * X ^ 2 + X ^ 3) * S : PowerSeries ℚ)⁻¹) * h2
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

lemma hG : X ^ 2 * (8 - 24 * X - 30 * X ^ 2 - 8 * X ^ 3) * G = (-1 + 5 * X - 2 * X ^ 2 - 7 * X ^ 3 - 4 * X ^ 4) + (1 - 3 * X - 2 * X ^ 2 + X ^ 3) * S := by
  have e : X ^ 2 * (8 - 24 * X - 30 * X ^ 2 - 8 * X ^ 3) * G = (8 - 24 * X - 30 * X ^ 2 - 8 * X ^ 3) * (X ^ 2 * G) := by ring
  rw [e, hGF]
  exact hF

lemma dP : derivative ℚ (-1 + 5 * X - 2 * X ^ 2 - 7 * X ^ 3 - 4 * X ^ 4 : PowerSeries ℚ) = 5 - 4 * X - 21 * X ^ 2 - 16 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dQ : derivative ℚ (1 - 3 * X - 2 * X ^ 2 + X ^ 3 : PowerSeries ℚ) = -3 - 4 * X + 3 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dDl : derivative ℚ (1 - 4 * X : PowerSeries ℚ) = -4 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dD : derivative ℚ (X ^ 2 * (8 - 24 * X - 30 * X ^ 2 - 8 * X ^ 3) : PowerSeries ℚ) = 16 * X - 72 * X ^ 2 - 120 * X ^ 3 - 40 * X ^ 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring


lemma hE0 : (16 * X ^ 2 - 160 * X ^ 3 + 436 * X ^ 4 + 68 * X ^ 5 - 984 * X ^ 6 - 508 * X ^ 7 + 96 * X ^ 8 + 64 * X ^ 9) * derivative ℚ G + (32 * X - 288 * X ^ 2 + 624 * X ^ 3 + 452 * X ^ 4 - 1176 * X ^ 5 - 1452 * X ^ 6 - 232 * X ^ 7 + 96 * X ^ 8) * G = 80 * X ^ 4 - 288 * X ^ 5 - 132 * X ^ 6 + 16 * X ^ 7 := by
  have h := ode S R (X ^ 2 * (8 - 24 * X - 30 * X ^ 2 - 8 * X ^ 3)) (-1 + 5 * X - 2 * X ^ 2 - 7 * X ^ 3 - 4 * X ^ 4) (1 - 3 * X - 2 * X ^ 2 + X ^ 3) G hS hG
  rw [dP, dQ, dD] at h
  unfold R at h
  rw [dDl] at h
  linear_combination h

lemma hE1 : (16 * X ^ 2 - 160 * X ^ 3 + 436 * X ^ 4 + 68 * X ^ 5 - 984 * X ^ 6 - 508 * X ^ 7 + 96 * X ^ 8 + 64 * X ^ 9) * derivative ℚ (derivative ℚ G) + (64 * X - 768 * X ^ 2 + 2368 * X ^ 3 + 792 * X ^ 4 - 7080 * X ^ 5 - 5008 * X ^ 6 + 536 * X ^ 7 + 672 * X ^ 8) * derivative ℚ G + (32 - 576 * X + 1872 * X ^ 2 + 1808 * X ^ 3 - 5880 * X ^ 4 - 8712 * X ^ 5 - 1624 * X ^ 6 + 768 * X ^ 7) * G
    = 320 * X ^ 3 - 1440 * X ^ 4 - 792 * X ^ 5 + 112 * X ^ 6 := by
  have h := congrArg (derivative ℚ) hE0
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero] at h
  push_cast at h
  linear_combination h

lemma hE2 : (16 * X ^ 2 - 160 * X ^ 3 + 436 * X ^ 4 + 68 * X ^ 5 - 984 * X ^ 6 - 508 * X ^ 7 + 96 * X ^ 8 + 64 * X ^ 9) * derivative ℚ (derivative ℚ (derivative ℚ G)) + (96 * X - 1248 * X ^ 2 + 4112 * X ^ 3 + 1132 * X ^ 4 - 12984 * X ^ 5 - 8564 * X ^ 6 + 1304 * X ^ 7 + 1248 * X ^ 8) * derivative ℚ (derivative ℚ G) + (96 - 2112 * X + 8976 * X ^ 2 + 4976 * X ^ 3 - 41280 * X ^ 4 - 38760 * X ^ 5 + 2128 * X ^ 6 + 6144 * X ^ 7) * derivative ℚ G + (-576 + 3744 * X + 5424 * X ^ 2 - 23520 * X ^ 3 - 43560 * X ^ 4 - 9744 * X ^ 5 + 5376 * X ^ 6) * G
    = 960 * X ^ 2 - 5760 * X ^ 3 - 3960 * X ^ 4 + 672 * X ^ 5 := by
  have h := congrArg (derivative ℚ) hE1
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero] at h
  push_cast at h
  linear_combination h


lemma hu : (16 - 160 * X + 436 * X ^ 2 + 68 * X ^ 3 - 984 * X ^ 4 - 508 * X ^ 5 + 96 * X ^ 6 + 64 * X ^ 7 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma hT : (6 * X ^ 3 - 21 * X ^ 4 - 12 * X ^ 5) * derivative ℚ (derivative ℚ (derivative ℚ G)) + (8 * X ^ 2 - 76 * X ^ 3 - 94 * X ^ 4) * derivative ℚ (derivative ℚ G) + (-36 * X - 10 * X ^ 2 - 158 * X ^ 3) * derivative ℚ G + (24 + 12 * X - 42 * X ^ 2) * G - (0) = 0 := by
  have hc : (X ^ 2 * (16 - 160 * X + 436 * X ^ 2 + 68 * X ^ 3 - 984 * X ^ 4 - 508 * X ^ 5 + 96 * X ^ 6 + 64 * X ^ 7) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu
  have hm : (X ^ 2 * (16 - 160 * X + 436 * X ^ 2 + 68 * X ^ 3 - 984 * X ^ 4 - 508 * X ^ 5 + 96 * X ^ 6 + 64 * X ^ 7)) ^ 3 * ((6 * X ^ 3 - 21 * X ^ 4 - 12 * X ^ 5) * derivative ℚ (derivative ℚ (derivative ℚ G)) + (8 * X ^ 2 - 76 * X ^ 3 - 94 * X ^ 4) * derivative ℚ (derivative ℚ G) + (-36 * X - 10 * X ^ 2 - 158 * X ^ 3) * derivative ℚ G + (24 + 12 * X - 42 * X ^ 2) * G - (0)) = 0 := by
    linear_combination (10240 * X ^ 5 - 283648 * X ^ 6 + 3153152 * X ^ 7 - 17194368 * X ^ 8 + 40931264 * X ^ 9 + 9880096 * X ^ 10 - 212193568 * X ^ 11 + 130769792 * X ^ 12 + 528879648 * X ^ 13 - 169747456 * X ^ 14 - 821433920 * X ^ 15 - 411144128 * X ^ 16 + 104307648 * X ^ 17 + 124006912 * X ^ 18 + 14704640 * X ^ 19 - 8609792 * X ^ 20 - 1949696 * X ^ 21) * hE0 + (-7168 * X ^ 6 + 183808 * X ^ 7 - 1885952 * X ^ 8 + 9470976 * X ^ 9 - 20570432 * X ^ 10 - 6395296 * X ^ 11 + 96453232 * X ^ 12 - 50285264 * X ^ 13 - 217160112 * X ^ 14 + 57047104 * X ^ 15 + 301281920 * X ^ 16 + 146981168 * X ^ 17 - 35113536 * X ^ 18 - 40589824 * X ^ 19 - 4548608 * X ^ 20 + 2650112 * X ^ 21 + 573440 * X ^ 22) * hE1 + (1536 * X ^ 7 - 36096 * X ^ 8 + 341760 * X ^ 9 - 1593216 * X ^ 10 + 3230688 * X ^ 11 + 921840 * X ^ 12 - 13285248 * X ^ 13 + 6515760 * X ^ 14 + 26742816 * X ^ 15 - 6533088 * X ^ 16 - 33522528 * X ^ 17 - 15798864 * X ^ 18 + 3424320 * X ^ 19 + 3927552 * X ^ 20 + 436224 * X ^ 21 - 233472 * X ^ 22 - 49152 * X ^ 23) * hE2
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


lemma hTC : C (6 : ℚ) * (X ^ 3 * dn 3 (PowerSeries.mk a))
      + C (-21 : ℚ) * (X ^ 4 * dn 3 (PowerSeries.mk a))
      + C (-12 : ℚ) * (X ^ 5 * dn 3 (PowerSeries.mk a))
      + C (8 : ℚ) * (X ^ 2 * dn 2 (PowerSeries.mk a))
      + C (-76 : ℚ) * (X ^ 3 * dn 2 (PowerSeries.mk a))
      + C (-94 : ℚ) * (X ^ 4 * dn 2 (PowerSeries.mk a))
      + C (-36 : ℚ) * (X ^ 1 * dn 1 (PowerSeries.mk a))
      + C (-10 : ℚ) * (X ^ 2 * dn 1 (PowerSeries.mk a))
      + C (-158 : ℚ) * (X ^ 3 * dn 1 (PowerSeries.mk a))
      + C (24 : ℚ) * (X ^ 0 * dn 0 (PowerSeries.mk a))
      + C (12 : ℚ) * (X ^ 1 * dn 0 (PowerSeries.mk a))
      + C (-42 : ℚ) * (X ^ 2 * dn 0 (PowerSeries.mk a)) = 0 := by
  have h := hT
  simp only [dn0, dn1, dn2, dn3]
  simp only [map_ofNat, map_neg, map_one]
  linear_combination h


lemma hrec (N : ℕ) :
    (6 * ((N : ℚ) + 3) ^ 3 - 10 * ((N : ℚ) + 3) ^ 2 - 32 * ((N : ℚ) + 3) + 24) * a (N + 3)
      + (-21 * ((N : ℚ) + 3) ^ 3 + 50 * ((N : ℚ) + 3) ^ 2 - 13 * ((N : ℚ) + 3) - 4) * a (N + 2)
      + (-12 * ((N : ℚ) + 3) ^ 3 + 14 * ((N : ℚ) + 3) ^ 2 - 2) * a (N + 1) = 0 := by
  have h := congrArg (coeff (N + 3)) hTC
  have e0_3 := coeff_term a 0 3 3 (N + 3) rfl (by omega)
  have e1_3 := coeff_term a 1 3 4 (N + 3) rfl (by omega)
  have e2_3 := coeff_term a 2 3 5 (N + 3) rfl (by omega)
  have e0_2 := coeff_term a 0 2 2 (N + 3) rfl (by omega)
  have e1_2 := coeff_term a 1 2 3 (N + 3) rfl (by omega)
  have e2_2 := coeff_term a 2 2 4 (N + 3) rfl (by omega)
  have e0_1 := coeff_term a 0 1 1 (N + 3) rfl (by omega)
  have e1_1 := coeff_term a 1 1 2 (N + 3) rfl (by omega)
  have e2_1 := coeff_term a 2 1 3 (N + 3) rfl (by omega)
  have e0_0 := coeff_term a 0 0 0 (N + 3) rfl (by omega)
  have e1_0 := coeff_term a 1 0 1 (N + 3) rfl (by omega)
  have e2_0 := coeff_term a 2 0 2 (N + 3) rfl (by omega)
  have t1 : N + 3 - 1 = N + 2 := by omega
  have t2 : N + 3 - 2 = N + 1 := by omega
  simp only [LinearMap.map_add, LinearMap.map_sub, coeff_C_mul, e0_3, e1_3, e2_3, e0_2, e1_2, e2_2, e0_1, e1_1, e2_1, e0_0, e1_0, e2_0, LinearMap.map_zero,
    mul_zero, sub_zero, add_zero] at h
  simp only [t1, t2, Nat.sub_zero, df1, df2, df3, Nat.descFactorial_zero, Nat.cast_one,
    mul_one] at h
  push_cast at h
  linear_combination h

end OMA.P119012

theorem OMA.solution : type_of% @OMA.S_oeis_a119012.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 3 := ⟨n - 3, by omega⟩
  have h := OMA.P119012.hrec N
  have t1 : N + 3 - 1 = N + 2 := by omega
  have t2 : N + 3 - 2 = N + 1 := by omega
  simp only [t1, t2]
  push_cast
  linear_combination h
