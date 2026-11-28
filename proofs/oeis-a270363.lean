import OMAStatements.S_oeis_a270363
import Mathlib

namespace OMA.P270363

open PowerSeries OMA.S_oeis_a270363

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
noncomputable def F : PowerSeries ℚ := ((1 - 4 * X - 3 * X ^ 2 + 12 * X ^ 3) + (-1 + 6 * X - X ^ 2) * S) * (2 - 10 * X + 8 * X ^ 2 + 2 * X ^ 3 - 8 * X ^ 4 : PowerSeries ℚ)⁻¹

lemma hD0 : constantCoeff (2 - 10 * X + 8 * X ^ 2 + 2 * X ^ 3 - 8 * X ^ 4 : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hF : (2 - 10 * X + 8 * X ^ 2 + 2 * X ^ 3 - 8 * X ^ 4) * F = (1 - 4 * X - 3 * X ^ 2 + 12 * X ^ 3) + (-1 + 6 * X - X ^ 2) * S := by
  unfold F
  rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ hD0, mul_one]

lemma a_eq (j : ℕ) : a j = coeff j F := by
  unfold a F
  congr 1
  try ring


lemma hGF : G = F := by
  ext j
  rw [G, coeff_mk, a_eq]

lemma hG : (2 - 10 * X + 8 * X ^ 2 + 2 * X ^ 3 - 8 * X ^ 4) * G = (1 - 4 * X - 3 * X ^ 2 + 12 * X ^ 3) + (-1 + 6 * X - X ^ 2) * S := by
  rw [hGF]
  exact hF

lemma dP : derivative ℚ (1 - 4 * X - 3 * X ^ 2 + 12 * X ^ 3 : PowerSeries ℚ) = -4 - 6 * X + 36 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dQ : derivative ℚ (-1 + 6 * X - X ^ 2 : PowerSeries ℚ) = 6 - 2 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dDl : derivative ℚ (1 - 4 * X : PowerSeries ℚ) = -4 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dD : derivative ℚ ((2 - 10 * X + 8 * X ^ 2 + 2 * X ^ 3 - 8 * X ^ 4) : PowerSeries ℚ) = -10 + 16 * X + 6 * X ^ 2 - 32 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring


lemma hE0 : (-4 + 60 * X - 316 * X ^ 2 + 672 * X ^ 3 - 424 * X ^ 4 - 196 * X ^ 5 + 416 * X ^ 6 - 64 * X ^ 7) * derivative ℚ G + (-12 + 80 * X - 120 * X ^ 2 + 80 * X ^ 3 - 692 * X ^ 4 + 1000 * X ^ 5 - 96 * X ^ 6) * G = -8 + 72 * X - 268 * X ^ 2 + 648 * X ^ 3 - 876 * X ^ 4 + 48 * X ^ 5 := by
  have h := ode S R ((2 - 10 * X + 8 * X ^ 2 + 2 * X ^ 3 - 8 * X ^ 4)) (1 - 4 * X - 3 * X ^ 2 + 12 * X ^ 3) (-1 + 6 * X - X ^ 2) G hS hG
  rw [dP, dQ, dD] at h
  unfold R at h
  rw [dDl] at h
  linear_combination h

lemma hE1 : (-4 + 60 * X - 316 * X ^ 2 + 672 * X ^ 3 - 424 * X ^ 4 - 196 * X ^ 5 + 416 * X ^ 6 - 64 * X ^ 7) * derivative ℚ (derivative ℚ G) + (48 - 552 * X + 1896 * X ^ 2 - 1616 * X ^ 3 - 1672 * X ^ 4 + 3496 * X ^ 5 - 544 * X ^ 6) * derivative ℚ G + (80 - 240 * X + 240 * X ^ 2 - 2768 * X ^ 3 + 5000 * X ^ 4 - 576 * X ^ 5) * G
    = 72 - 536 * X + 1944 * X ^ 2 - 3504 * X ^ 3 + 240 * X ^ 4 := by
  have h := congrArg (derivative ℚ) hE0
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero] at h
  push_cast at h
  linear_combination h

lemma hE2 : (-4 + 60 * X - 316 * X ^ 2 + 672 * X ^ 3 - 424 * X ^ 4 - 196 * X ^ 5 + 416 * X ^ 6 - 64 * X ^ 7) * derivative ℚ (derivative ℚ (derivative ℚ G)) + (108 - 1184 * X + 3912 * X ^ 2 - 3312 * X ^ 3 - 2652 * X ^ 4 + 5992 * X ^ 5 - 992 * X ^ 6) * derivative ℚ (derivative ℚ G) + (-472 + 3552 * X - 4608 * X ^ 2 - 9456 * X ^ 3 + 22480 * X ^ 4 - 3840 * X ^ 5) * derivative ℚ G + (-240 + 480 * X - 8304 * X ^ 2 + 20000 * X ^ 3 - 2880 * X ^ 4) * G
    = -536 + 3888 * X - 10512 * X ^ 2 + 960 * X ^ 3 := by
  have h := congrArg (derivative ℚ) hE1
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero] at h
  push_cast at h
  linear_combination h


lemma hu : (-4 + 60 * X - 316 * X ^ 2 + 672 * X ^ 3 - 424 * X ^ 4 - 196 * X ^ 5 + 416 * X ^ 6 - 64 * X ^ 7 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma hT : (7 * X ^ 3 - 35 * X ^ 4 + 28 * X ^ 5 + 7 * X ^ 6 - 28 * X ^ 7) * derivative ℚ (derivative ℚ (derivative ℚ G)) + (4 * X ^ 2 - 111 * X ^ 3 + 170 * X ^ 4 + 67 * X ^ 5 - 338 * X ^ 6) * derivative ℚ (derivative ℚ G) + (-12 * X + 72 * X ^ 2 + 104 * X ^ 3 + 138 * X ^ 4 - 952 * X ^ 5) * derivative ℚ G + (-36 * X - 20 * X ^ 2 + 30 * X ^ 3 - 528 * X ^ 4) * G - (-24 * X + 24 * X ^ 2 + 126 * X ^ 3) = 0 := by
  have hc : (X ^ 0 * (-4 + 60 * X - 316 * X ^ 2 + 672 * X ^ 3 - 424 * X ^ 4 - 196 * X ^ 5 + 416 * X ^ 6 - 64 * X ^ 7) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu
  have hm : (X ^ 0 * (-4 + 60 * X - 316 * X ^ 2 + 672 * X ^ 3 - 424 * X ^ 4 - 196 * X ^ 5 + 416 * X ^ 6 - 64 * X ^ 7)) ^ 3 * ((7 * X ^ 3 - 35 * X ^ 4 + 28 * X ^ 5 + 7 * X ^ 6 - 28 * X ^ 7) * derivative ℚ (derivative ℚ (derivative ℚ G)) + (4 * X ^ 2 - 111 * X ^ 3 + 170 * X ^ 4 + 67 * X ^ 5 - 338 * X ^ 6) * derivative ℚ (derivative ℚ G) + (-12 * X + 72 * X ^ 2 + 104 * X ^ 3 + 138 * X ^ 4 - 952 * X ^ 5) * derivative ℚ G + (-36 * X - 20 * X ^ 2 + 30 * X ^ 3 - 528 * X ^ 4) * G - (-24 * X + 24 * X ^ 2 + 126 * X ^ 3)) = 0 := by
    linear_combination (-192 * X + 7680 * X ^ 2 - 125024 * X ^ 3 + 1101152 * X ^ 4 - 5792320 * X ^ 5 + 18677856 * X ^ 6 - 35416992 * X ^ 7 + 30737312 * X ^ 8 + 16103136 * X ^ 9 - 69331200 * X ^ 10 + 58773728 * X ^ 11 + 11933952 * X ^ 12 - 54365952 * X ^ 13 + 26998112 * X ^ 14 + 11929600 * X ^ 15 - 14634496 * X ^ 16 + 1325056 * X ^ 17 + 2228224 * X ^ 18 - 360448 * X ^ 19) * hE0 + (64 * X ^ 2 - 672 * X ^ 3 - 13120 * X ^ 4 + 316448 * X ^ 5 - 2856800 * X ^ 6 + 14371392 * X ^ 7 - 43729600 * X ^ 8 + 78998080 * X ^ 9 - 68627808 * X ^ 10 - 22736416 * X ^ 11 + 125150368 * X ^ 12 - 116439360 * X ^ 13 + 3671136 * X ^ 14 + 74351584 * X ^ 15 - 49976320 * X ^ 16 - 1002496 * X ^ 17 + 13942784 * X ^ 18 - 4464640 * X ^ 19 + 393216 * X ^ 20) * hE1 + (112 * X ^ 3 - 3920 * X ^ 4 + 60144 * X ^ 5 - 530880 * X ^ 6 + 2970352 * X ^ 7 - 10910144 * X ^ 8 + 26113696 * X ^ 9 - 37786448 * X ^ 10 + 22293376 * X ^ 11 + 24804640 * X ^ 12 - 61687472 * X ^ 13 + 43288336 * X ^ 14 + 9263744 * X ^ 15 - 34598032 * X ^ 16 + 17889088 * X ^ 17 + 2799104 * X ^ 18 - 5806080 * X ^ 19 + 1519616 * X ^ 20 - 114688 * X ^ 21) * hE2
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


lemma hTC : C (7 : ℚ) * (X ^ 3 * dn 3 (PowerSeries.mk a))
      + C (-35 : ℚ) * (X ^ 4 * dn 3 (PowerSeries.mk a))
      + C (28 : ℚ) * (X ^ 5 * dn 3 (PowerSeries.mk a))
      + C (7 : ℚ) * (X ^ 6 * dn 3 (PowerSeries.mk a))
      + C (-28 : ℚ) * (X ^ 7 * dn 3 (PowerSeries.mk a))
      + C (4 : ℚ) * (X ^ 2 * dn 2 (PowerSeries.mk a))
      + C (-111 : ℚ) * (X ^ 3 * dn 2 (PowerSeries.mk a))
      + C (170 : ℚ) * (X ^ 4 * dn 2 (PowerSeries.mk a))
      + C (67 : ℚ) * (X ^ 5 * dn 2 (PowerSeries.mk a))
      + C (-338 : ℚ) * (X ^ 6 * dn 2 (PowerSeries.mk a))
      + C (-12 : ℚ) * (X ^ 1 * dn 1 (PowerSeries.mk a))
      + C (72 : ℚ) * (X ^ 2 * dn 1 (PowerSeries.mk a))
      + C (104 : ℚ) * (X ^ 3 * dn 1 (PowerSeries.mk a))
      + C (138 : ℚ) * (X ^ 4 * dn 1 (PowerSeries.mk a))
      + C (-952 : ℚ) * (X ^ 5 * dn 1 (PowerSeries.mk a))
      + C (-36 : ℚ) * (X ^ 1 * dn 0 (PowerSeries.mk a))
      + C (-20 : ℚ) * (X ^ 2 * dn 0 (PowerSeries.mk a))
      + C (30 : ℚ) * (X ^ 3 * dn 0 (PowerSeries.mk a))
      + C (-528 : ℚ) * (X ^ 4 * dn 0 (PowerSeries.mk a))
      - (C (-24 : ℚ) * X ^ 1 + C (24 : ℚ) * X ^ 2 + C (126 : ℚ) * X ^ 3) = 0 := by
  have h := hT
  simp only [dn0, dn1, dn2, dn3]
  simp only [map_ofNat, map_neg, map_one]
  linear_combination h


lemma hrec (N : ℕ) :
    (7 * ((N : ℚ) + 4) ^ 3 - 17 * ((N : ℚ) + 4) ^ 2 - 2 * ((N : ℚ) + 4)) * a (N + 4)
      + (-35 * ((N : ℚ) + 4) ^ 3 + 99 * ((N : ℚ) + 4) ^ 2 + 20 * ((N : ℚ) + 4) - 120) * a (N + 3)
      + (28 * ((N : ℚ) + 4) ^ 3 - 82 * ((N : ℚ) + 4) ^ 2 - 18 * ((N : ℚ) + 4) + 120) * a (N + 2)
      + (7 * ((N : ℚ) + 4) ^ 3 - 17 * ((N : ℚ) + 4) ^ 2 - 2 * ((N : ℚ) + 4)) * a (N + 1)
      + (-28 * ((N : ℚ) + 4) ^ 3 + 82 * ((N : ℚ) + 4) ^ 2 + 18 * ((N : ℚ) + 4) - 120) * a N = 0 := by
  have h := congrArg (coeff (N + 4)) hTC
  have e0_3 := coeff_term a 0 3 3 (N + 4) rfl (by omega)
  have e1_3 := coeff_term a 1 3 4 (N + 4) rfl (by omega)
  have e2_3 := coeff_term a 2 3 5 (N + 4) rfl (by omega)
  have e3_3 := coeff_term a 3 3 6 (N + 4) rfl (by omega)
  have e4_3 := coeff_term a 4 3 7 (N + 4) rfl (by omega)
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
  have s2 : coeff (N + 4) (X ^ 2 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s3 : coeff (N + 4) (X ^ 3 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have t1 : N + 4 - 1 = N + 3 := by omega
  have t2 : N + 4 - 2 = N + 2 := by omega
  have t3 : N + 4 - 3 = N + 1 := by omega
  have t4 : N + 4 - 4 = N := by omega
  simp only [LinearMap.map_add, LinearMap.map_sub, coeff_C_mul, e0_3, e1_3, e2_3, e3_3, e4_3, e0_2, e1_2, e2_2, e3_2, e4_2, e0_1, e1_1, e2_1, e3_1, e4_1, e1_0, e2_0, e3_0, e4_0, s1, s2, s3, LinearMap.map_zero,
    mul_zero, sub_zero, add_zero] at h
  simp only [t1, t2, t3, t4, Nat.sub_zero, df1, df2, df3, Nat.descFactorial_zero, Nat.cast_one,
    mul_one] at h
  push_cast at h
  linear_combination h

end OMA.P270363

theorem OMA.solution : type_of% @OMA.S_oeis_a270363.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 4 := ⟨n - 4, by omega⟩
  have h := OMA.P270363.hrec N
  have t1 : N + 4 - 1 = N + 3 := by omega
  have t2 : N + 4 - 2 = N + 2 := by omega
  have t3 : N + 4 - 3 = N + 1 := by omega
  have t4 : N + 4 - 4 = N := by omega
  simp only [t1, t2, t3, t4]
  push_cast
  linear_combination h
