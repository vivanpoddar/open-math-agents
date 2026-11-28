import OMAStatements.S_oeis_a268399
import Mathlib

namespace OMA.P268399

open PowerSeries OMA.S_oeis_a268399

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
noncomputable def F : PowerSeries ℚ := ((1 - 4 * X + X ^ 2 - X ^ 4 + 10 * X ^ 5) + (-1 + 2 * X + X ^ 2 + 2 * X ^ 3 + 5 * X ^ 4) * S) * (2 : PowerSeries ℚ)⁻¹

lemma hD0 : constantCoeff (2 : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hF : (2) * F = (1 - 4 * X + X ^ 2 - X ^ 4 + 10 * X ^ 5) + (-1 + 2 * X + X ^ 2 + 2 * X ^ 3 + 5 * X ^ 4) * S := by
  unfold F
  rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ hD0, mul_one]

lemma a_eq (j : ℕ) : a j = coeff (j + 2) F := by
  unfold a F
  congr 1
  try ring


lemma hconj : constantCoeff ((1 - 4 * X + X ^ 2 - X ^ 4 + 10 * X ^ 5) - (-1 + 2 * X + X ^ 2 + 2 * X ^ 3 + 5 * X ^ 4) * S : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hFX : F = X ^ 2 * ((56 * X ^ 5 + 56 * X ^ 6 + 80 * X ^ 7 + 100 * X ^ 8) * ((1 - 4 * X + X ^ 2 - X ^ 4 + 10 * X ^ 5) - (-1 + 2 * X + X ^ 2 + 2 * X ^ 3 + 5 * X ^ 4) * S : PowerSeries ℚ)⁻¹ * (2 : PowerSeries ℚ)⁻¹) := by
  have h1 := PowerSeries.mul_inv_cancel _ hconj
  have h2 := hS
  unfold F
  unfold R at h2
  have key : ((1 - 4 * X + X ^ 2 - X ^ 4 + 10 * X ^ 5) + (-1 + 2 * X + X ^ 2 + 2 * X ^ 3 + 5 * X ^ 4) * S) = X ^ 2 * ((56 * X ^ 5 + 56 * X ^ 6 + 80 * X ^ 7 + 100 * X ^ 8) * ((1 - 4 * X + X ^ 2 - X ^ 4 + 10 * X ^ 5) - (-1 + 2 * X + X ^ 2 + 2 * X ^ 3 + 5 * X ^ 4) * S : PowerSeries ℚ)⁻¹) := by
    linear_combination (-((1 - 4 * X + X ^ 2 - X ^ 4 + 10 * X ^ 5) + (-1 + 2 * X + X ^ 2 + 2 * X ^ 3 + 5 * X ^ 4) * S)) * h1
      + (-((-1 + 2 * X + X ^ 2 + 2 * X ^ 3 + 5 * X ^ 4 : PowerSeries ℚ) ^ 2) * ((1 - 4 * X + X ^ 2 - X ^ 4 + 10 * X ^ 5) - (-1 + 2 * X + X ^ 2 + 2 * X ^ 3 + 5 * X ^ 4) * S : PowerSeries ℚ)⁻¹) * h2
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

lemma hG : X ^ 2 * (2) * G = (1 - 4 * X + X ^ 2 - X ^ 4 + 10 * X ^ 5) + (-1 + 2 * X + X ^ 2 + 2 * X ^ 3 + 5 * X ^ 4) * S := by
  have e : X ^ 2 * (2) * G = (2) * (X ^ 2 * G) := by ring
  rw [e, hGF]
  exact hF

lemma dP : derivative ℚ (1 - 4 * X + X ^ 2 - X ^ 4 + 10 * X ^ 5 : PowerSeries ℚ) = -4 + 2 * X - 4 * X ^ 3 + 50 * X ^ 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dQ : derivative ℚ (-1 + 2 * X + X ^ 2 + 2 * X ^ 3 + 5 * X ^ 4 : PowerSeries ℚ) = 2 + 2 * X + 6 * X ^ 2 + 20 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dDl : derivative ℚ (1 - 4 * X : PowerSeries ℚ) = -4 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dD : derivative ℚ (X ^ 2 * (2) : PowerSeries ℚ) = 4 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring


lemma hE0 : (-4 * X ^ 2 + 24 * X ^ 3 - 28 * X ^ 4 - 8 * X ^ 5 - 12 * X ^ 6 - 80 * X ^ 7) * derivative ℚ G + (-8 * X + 32 * X ^ 2 - 16 * X ^ 3 + 8 * X ^ 5 + 200 * X ^ 6) * G = -392 * X ^ 6 - 112 * X ^ 7 - 160 * X ^ 8 - 200 * X ^ 9 := by
  have h := ode S R (X ^ 2 * (2)) (1 - 4 * X + X ^ 2 - X ^ 4 + 10 * X ^ 5) (-1 + 2 * X + X ^ 2 + 2 * X ^ 3 + 5 * X ^ 4) G hS hG
  rw [dP, dQ, dD] at h
  unfold R at h
  rw [dDl] at h
  linear_combination h

lemma hE1 : (-4 * X ^ 2 + 24 * X ^ 3 - 28 * X ^ 4 - 8 * X ^ 5 - 12 * X ^ 6 - 80 * X ^ 7) * derivative ℚ (derivative ℚ G) + (-16 * X + 104 * X ^ 2 - 128 * X ^ 3 - 40 * X ^ 4 - 64 * X ^ 5 - 360 * X ^ 6) * derivative ℚ G + (-8 + 64 * X - 48 * X ^ 2 + 40 * X ^ 4 + 1200 * X ^ 5) * G
    = -2352 * X ^ 5 - 784 * X ^ 6 - 1280 * X ^ 7 - 1800 * X ^ 8 := by
  have h := congrArg (derivative ℚ) hE0
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero] at h
  push_cast at h
  linear_combination h


lemma hu : (-4 + 24 * X - 28 * X ^ 2 - 8 * X ^ 3 - 12 * X ^ 4 - 80 * X ^ 5 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma hT : (-641 * X ^ 2 - 641 * X ^ 3 - 4067 * X ^ 4 + 67548 * X ^ 5) * derivative ℚ (derivative ℚ G) + (3369 * X - 3604 * X ^ 2 - 9833 * X ^ 3 - 38694 * X ^ 4) * derivative ℚ G + (10584 + 20370 * X + 84920 * X ^ 2 - 156570 * X ^ 3) * G - (204526 * X ^ 5 + 663180 * X ^ 6) = 0 := by
  have hc : (X ^ 2 * (-4 + 24 * X - 28 * X ^ 2 - 8 * X ^ 3 - 12 * X ^ 4 - 80 * X ^ 5) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu
  have hm : (X ^ 2 * (-4 + 24 * X - 28 * X ^ 2 - 8 * X ^ 3 - 12 * X ^ 4 - 80 * X ^ 5)) ^ 2 * ((-641 * X ^ 2 - 641 * X ^ 3 - 4067 * X ^ 4 + 67548 * X ^ 5) * derivative ℚ (derivative ℚ G) + (3369 * X - 3604 * X ^ 2 - 9833 * X ^ 3 - 38694 * X ^ 4) * derivative ℚ G + (10584 + 20370 * X + 84920 * X ^ 2 - 156570 * X ^ 3) * G - (204526 * X ^ 5 + 663180 * X ^ 6)) = 0 := by
    linear_combination (-23732 * X ^ 3 + 151680 * X ^ 4 - 221952 * X ^ 5 + 1388792 * X ^ 6 - 8277160 * X ^ 7 + 9147504 * X ^ 8 + 2926740 * X ^ 9 + 4109920 * X ^ 10 + 27412800 * X ^ 11) * hE0 + (2564 * X ^ 4 - 12820 * X ^ 5 + 18832 * X ^ 6 - 344724 * X ^ 7 + 1747848 * X ^ 8 - 1799836 * X ^ 9 - 440300 * X ^ 10 - 485216 * X ^ 11 - 5403840 * X ^ 12) * hE1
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

lemma dn4 : dn 4 (PowerSeries.mk a)
    = derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G))) := rfl

lemma dn5 : dn 5 (PowerSeries.mk a)
    = derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ (derivative ℚ G)))) := rfl

lemma dn0 : dn 0 (PowerSeries.mk a) = G := rfl

lemma dn1 : dn 1 (PowerSeries.mk a) = derivative ℚ G := rfl

lemma dn2 : dn 2 (PowerSeries.mk a) = derivative ℚ (derivative ℚ G) := rfl

lemma dn3 : dn 3 (PowerSeries.mk a) = derivative ℚ (derivative ℚ (derivative ℚ G)) := rfl


lemma hTC : C (-641 : ℚ) * (X ^ 2 * dn 2 (PowerSeries.mk a))
      + C (-641 : ℚ) * (X ^ 3 * dn 2 (PowerSeries.mk a))
      + C (-4067 : ℚ) * (X ^ 4 * dn 2 (PowerSeries.mk a))
      + C (67548 : ℚ) * (X ^ 5 * dn 2 (PowerSeries.mk a))
      + C (3369 : ℚ) * (X ^ 1 * dn 1 (PowerSeries.mk a))
      + C (-3604 : ℚ) * (X ^ 2 * dn 1 (PowerSeries.mk a))
      + C (-9833 : ℚ) * (X ^ 3 * dn 1 (PowerSeries.mk a))
      + C (-38694 : ℚ) * (X ^ 4 * dn 1 (PowerSeries.mk a))
      + C (10584 : ℚ) * (X ^ 0 * dn 0 (PowerSeries.mk a))
      + C (20370 : ℚ) * (X ^ 1 * dn 0 (PowerSeries.mk a))
      + C (84920 : ℚ) * (X ^ 2 * dn 0 (PowerSeries.mk a))
      + C (-156570 : ℚ) * (X ^ 3 * dn 0 (PowerSeries.mk a))
      - (C (204526 : ℚ) * X ^ 5 + C (663180 : ℚ) * X ^ 6) = 0 := by
  have h := hT
  simp only [dn0, dn1, dn2, dn3, dn4, dn5]
  simp only [map_ofNat, map_neg, map_one]
  linear_combination h


lemma hrec (N : ℕ) :
    (-641 * ((N : ℚ) + 8) ^ 2 + 4010 * ((N : ℚ) + 8) + 10584) * a (N + 8)
      + (-641 * ((N : ℚ) + 8) ^ 2 - 1681 * ((N : ℚ) + 8) + 22692) * a (N + 7)
      + (-4067 * ((N : ℚ) + 8) ^ 2 + 10502 * ((N : ℚ) + 8) + 80184) * a (N + 6)
      + (67548 * ((N : ℚ) + 8) ^ 2 - 511530 * ((N : ℚ) + 8) + 770088) * a (N + 5) = 0 := by
  have h := congrArg (coeff (N + 8)) hTC
  have e0_2 := coeff_term a 0 2 2 (N + 8) rfl (by omega)
  have e1_2 := coeff_term a 1 2 3 (N + 8) rfl (by omega)
  have e2_2 := coeff_term a 2 2 4 (N + 8) rfl (by omega)
  have e3_2 := coeff_term a 3 2 5 (N + 8) rfl (by omega)
  have e0_1 := coeff_term a 0 1 1 (N + 8) rfl (by omega)
  have e1_1 := coeff_term a 1 1 2 (N + 8) rfl (by omega)
  have e2_1 := coeff_term a 2 1 3 (N + 8) rfl (by omega)
  have e3_1 := coeff_term a 3 1 4 (N + 8) rfl (by omega)
  have e0_0 := coeff_term a 0 0 0 (N + 8) rfl (by omega)
  have e1_0 := coeff_term a 1 0 1 (N + 8) rfl (by omega)
  have e2_0 := coeff_term a 2 0 2 (N + 8) rfl (by omega)
  have e3_0 := coeff_term a 3 0 3 (N + 8) rfl (by omega)
  have s5 : coeff (N + 8) (X ^ 5 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s6 : coeff (N + 8) (X ^ 6 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have t1 : N + 8 - 1 = N + 7 := by omega
  have t2 : N + 8 - 2 = N + 6 := by omega
  have t3 : N + 8 - 3 = N + 5 := by omega
  simp only [LinearMap.map_add, LinearMap.map_sub, coeff_C_mul, e0_2, e1_2, e2_2, e3_2, e0_1, e1_1, e2_1, e3_1, e0_0, e1_0, e2_0, e3_0, s5, s6, LinearMap.map_zero,
    mul_zero, sub_zero, add_zero] at h
  simp only [t1, t2, t3, Nat.sub_zero, df1, df2, df3, df4, df5, Nat.descFactorial_zero, Nat.cast_one,
    mul_one] at h
  push_cast at h
  linear_combination h

end OMA.P268399

theorem OMA.solution : type_of% @OMA.S_oeis_a268399.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 8 := ⟨n - 8, by omega⟩
  have h := OMA.P268399.hrec N
  have t1 : N + 8 - 1 = N + 7 := by omega
  have t2 : N + 8 - 2 = N + 6 := by omega
  have t3 : N + 8 - 3 = N + 5 := by omega
  simp only [t1, t2, t3]
  push_cast
  linear_combination h
