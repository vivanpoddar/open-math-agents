import OMAStatements.S_oeis_a165540
import Mathlib

namespace OMA.P165540

open PowerSeries OMA.S_oeis_a165540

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
noncomputable def F : PowerSeries ℚ := ((-2 + 21 * X - 78 * X ^ 2 + 122 * X ^ 3 - 77 * X ^ 4 + 20 * X ^ 5) + (2 - 17 * X + 48 * X ^ 2 - 50 * X ^ 3 + 13 * X ^ 4) * S) * (2 - 14 * X + 26 * X ^ 2 - 8 * X ^ 3 : PowerSeries ℚ)⁻¹

lemma hD0 : constantCoeff (2 - 14 * X + 26 * X ^ 2 - 8 * X ^ 3 : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hF : (2 - 14 * X + 26 * X ^ 2 - 8 * X ^ 3) * F = (-2 + 21 * X - 78 * X ^ 2 + 122 * X ^ 3 - 77 * X ^ 4 + 20 * X ^ 5) + (2 - 17 * X + 48 * X ^ 2 - 50 * X ^ 3 + 13 * X ^ 4) * S := by
  unfold F
  rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ hD0, mul_one]

lemma a_eq (j : ℕ) : a j = coeff (j + 3) F := by
  unfold a F
  congr 1
  try ring


lemma hconj : constantCoeff ((-2 + 21 * X - 78 * X ^ 2 + 122 * X ^ 3 - 77 * X ^ 4 + 20 * X ^ 5) - (2 - 17 * X + 48 * X ^ 2 - 50 * X ^ 3 + 13 * X ^ 4) * S : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hFX : F = X ^ 3 * ((-8 + 132 * X - 880 * X ^ 2 + 3020 * X ^ 3 - 5616 * X ^ 4 + 5440 * X ^ 5 - 2404 * X ^ 6 + 400 * X ^ 7) * ((-2 + 21 * X - 78 * X ^ 2 + 122 * X ^ 3 - 77 * X ^ 4 + 20 * X ^ 5) - (2 - 17 * X + 48 * X ^ 2 - 50 * X ^ 3 + 13 * X ^ 4) * S : PowerSeries ℚ)⁻¹ * (2 - 14 * X + 26 * X ^ 2 - 8 * X ^ 3 : PowerSeries ℚ)⁻¹) := by
  have h1 := PowerSeries.mul_inv_cancel _ hconj
  have h2 := hS
  unfold F
  unfold R at h2
  have key : ((-2 + 21 * X - 78 * X ^ 2 + 122 * X ^ 3 - 77 * X ^ 4 + 20 * X ^ 5) + (2 - 17 * X + 48 * X ^ 2 - 50 * X ^ 3 + 13 * X ^ 4) * S) = X ^ 3 * ((-8 + 132 * X - 880 * X ^ 2 + 3020 * X ^ 3 - 5616 * X ^ 4 + 5440 * X ^ 5 - 2404 * X ^ 6 + 400 * X ^ 7) * ((-2 + 21 * X - 78 * X ^ 2 + 122 * X ^ 3 - 77 * X ^ 4 + 20 * X ^ 5) - (2 - 17 * X + 48 * X ^ 2 - 50 * X ^ 3 + 13 * X ^ 4) * S : PowerSeries ℚ)⁻¹) := by
    linear_combination (-((-2 + 21 * X - 78 * X ^ 2 + 122 * X ^ 3 - 77 * X ^ 4 + 20 * X ^ 5) + (2 - 17 * X + 48 * X ^ 2 - 50 * X ^ 3 + 13 * X ^ 4) * S)) * h1
      + (-((2 - 17 * X + 48 * X ^ 2 - 50 * X ^ 3 + 13 * X ^ 4 : PowerSeries ℚ) ^ 2) * ((-2 + 21 * X - 78 * X ^ 2 + 122 * X ^ 3 - 77 * X ^ 4 + 20 * X ^ 5) - (2 - 17 * X + 48 * X ^ 2 - 50 * X ^ 3 + 13 * X ^ 4) * S : PowerSeries ℚ)⁻¹) * h2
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

lemma hG : X ^ 3 * (2 - 14 * X + 26 * X ^ 2 - 8 * X ^ 3) * G = (-2 + 21 * X - 78 * X ^ 2 + 122 * X ^ 3 - 77 * X ^ 4 + 20 * X ^ 5) + (2 - 17 * X + 48 * X ^ 2 - 50 * X ^ 3 + 13 * X ^ 4) * S := by
  have e : X ^ 3 * (2 - 14 * X + 26 * X ^ 2 - 8 * X ^ 3) * G = (2 - 14 * X + 26 * X ^ 2 - 8 * X ^ 3) * (X ^ 3 * G) := by ring
  rw [e, hGF]
  exact hF

lemma dP : derivative ℚ (-2 + 21 * X - 78 * X ^ 2 + 122 * X ^ 3 - 77 * X ^ 4 + 20 * X ^ 5 : PowerSeries ℚ) = 21 - 156 * X + 366 * X ^ 2 - 308 * X ^ 3 + 100 * X ^ 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dQ : derivative ℚ (2 - 17 * X + 48 * X ^ 2 - 50 * X ^ 3 + 13 * X ^ 4 : PowerSeries ℚ) = -17 + 96 * X - 150 * X ^ 2 + 52 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dDl : derivative ℚ (1 - 4 * X : PowerSeries ℚ) = -4 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dD : derivative ℚ (X ^ 3 * (2 - 14 * X + 26 * X ^ 2 - 8 * X ^ 3) : PowerSeries ℚ) = 6 * X ^ 2 - 56 * X ^ 3 + 130 * X ^ 4 - 48 * X ^ 5 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring


lemma hE0 : (8 * X ^ 3 - 156 * X ^ 4 + 1268 * X ^ 5 - 5548 * X ^ 6 + 14060 * X ^ 7 - 20612 * X ^ 8 + 16404 * X ^ 9 - 6112 * X ^ 10 + 832 * X ^ 11) * derivative ℚ G + (24 * X ^ 2 - 440 * X ^ 3 + 3332 * X ^ 4 - 13432 * X ^ 5 + 30940 * X ^ 6 - 40616 * X ^ 7 + 28700 * X ^ 8 - 9768 * X ^ 9 + 1248 * X ^ 10) * G = 24 * X ^ 2 - 408 * X ^ 3 + 2816 * X ^ 4 - 10048 * X ^ 5 + 19480 * X ^ 6 - 19568 * X ^ 7 + 8516 * X ^ 8 - 1040 * X ^ 9 := by
  have h := ode S R (X ^ 3 * (2 - 14 * X + 26 * X ^ 2 - 8 * X ^ 3)) (-2 + 21 * X - 78 * X ^ 2 + 122 * X ^ 3 - 77 * X ^ 4 + 20 * X ^ 5) (2 - 17 * X + 48 * X ^ 2 - 50 * X ^ 3 + 13 * X ^ 4) G hS hG
  rw [dP, dQ, dD] at h
  unfold R at h
  rw [dDl] at h
  linear_combination h

lemma hE1 : (8 * X ^ 3 - 156 * X ^ 4 + 1268 * X ^ 5 - 5548 * X ^ 6 + 14060 * X ^ 7 - 20612 * X ^ 8 + 16404 * X ^ 9 - 6112 * X ^ 10 + 832 * X ^ 11) * derivative ℚ (derivative ℚ G) + (48 * X ^ 2 - 1064 * X ^ 3 + 9672 * X ^ 4 - 46720 * X ^ 5 + 129360 * X ^ 6 - 205512 * X ^ 7 + 176336 * X ^ 8 - 70888 * X ^ 9 + 10400 * X ^ 10) * derivative ℚ G + (48 * X - 1320 * X ^ 2 + 13328 * X ^ 3 - 67160 * X ^ 4 + 185640 * X ^ 5 - 284312 * X ^ 6 + 229600 * X ^ 7 - 87912 * X ^ 8 + 12480 * X ^ 9) * G
    = 48 * X - 1224 * X ^ 2 + 11264 * X ^ 3 - 50240 * X ^ 4 + 116880 * X ^ 5 - 136976 * X ^ 6 + 68128 * X ^ 7 - 9360 * X ^ 8 := by
  have h := congrArg (derivative ℚ) hE0
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero] at h
  push_cast at h
  linear_combination h


lemma hu : (8 - 156 * X + 1268 * X ^ 2 - 5548 * X ^ 3 + 14060 * X ^ 4 - 20612 * X ^ 5 + 16404 * X ^ 6 - 6112 * X ^ 7 + 832 * X ^ 8 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma hT : (14681 * X ^ 2 + 14681 * X ^ 3 - 888761 * X ^ 4 + 3270446 * X ^ 5 - 3817006 * X ^ 6 + 1029912 * X ^ 7) * derivative ℚ (derivative ℚ G) + (246678 * X - 2652740 * X ^ 2 + 8327734 * X ^ 3 - 6808548 * X ^ 4 - 3547748 * X ^ 5 + 3239652 * X ^ 6) * derivative ℚ G + (563862 - 7579320 * X + 27478376 * X ^ 2 - 33108972 * X ^ 3 + 10369488 * X ^ 4 + 997308 * X ^ 5) * G - (563862 - 6768780 * X + 19419476 * X ^ 2 - 14661846 * X ^ 3 + 456300 * X ^ 4) = 0 := by
  have hc : (X ^ 3 * (8 - 156 * X + 1268 * X ^ 2 - 5548 * X ^ 3 + 14060 * X ^ 4 - 20612 * X ^ 5 + 16404 * X ^ 6 - 6112 * X ^ 7 + 832 * X ^ 8) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu
  have hm : (X ^ 3 * (8 - 156 * X + 1268 * X ^ 2 - 5548 * X ^ 3 + 14060 * X ^ 4 - 20612 * X ^ 5 + 16404 * X ^ 6 - 6112 * X ^ 7 + 832 * X ^ 8)) ^ 2 * ((14681 * X ^ 2 + 14681 * X ^ 3 - 888761 * X ^ 4 + 3270446 * X ^ 5 - 3817006 * X ^ 6 + 1029912 * X ^ 7) * derivative ℚ (derivative ℚ G) + (246678 * X - 2652740 * X ^ 2 + 8327734 * X ^ 3 - 6808548 * X ^ 4 - 3547748 * X ^ 5 + 3239652 * X ^ 6) * derivative ℚ G + (563862 - 7579320 * X + 27478376 * X ^ 2 - 33108972 * X ^ 3 + 10369488 * X ^ 4 + 997308 * X ^ 5) * G - (563862 - 6768780 * X + 19419476 * X ^ 2 - 14661846 * X ^ 3 + 456300 * X ^ 4)) = 0 := by
    linear_combination (1268736 * X ^ 4 - 44787792 * X ^ 5 + 709523496 * X ^ 6 - 6644560176 * X ^ 7 + 40824841800 * X ^ 8 - 172785602808 * X ^ 9 + 514790218296 * X ^ 10 - 1084167752808 * X ^ 11 + 1597119663888 * X ^ 12 - 1603640413800 * X ^ 13 + 1049382890256 * X ^ 14 - 417040746912 * X ^ 15 + 89952784896 * X ^ 16 - 8015694336 * X ^ 17) * hE0 + (117448 * X ^ 5 - 2172788 * X ^ 6 + 9215184 * X ^ 7 + 101975604 * X ^ 8 - 1542709900 * X ^ 9 + 9585273876 * X ^ 10 - 35702821596 * X ^ 11 + 86935387048 * X ^ 12 - 141448240212 * X ^ 13 + 152249408400 * X ^ 14 - 104571127672 * X ^ 15 + 42945228192 * X ^ 16 - 9470571136 * X ^ 17 + 856886784 * X ^ 18) * hE1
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


lemma hTC : C (14681 : ℚ) * (X ^ 2 * dn 2 (PowerSeries.mk a))
      + C (14681 : ℚ) * (X ^ 3 * dn 2 (PowerSeries.mk a))
      + C (-888761 : ℚ) * (X ^ 4 * dn 2 (PowerSeries.mk a))
      + C (3270446 : ℚ) * (X ^ 5 * dn 2 (PowerSeries.mk a))
      + C (-3817006 : ℚ) * (X ^ 6 * dn 2 (PowerSeries.mk a))
      + C (1029912 : ℚ) * (X ^ 7 * dn 2 (PowerSeries.mk a))
      + C (246678 : ℚ) * (X ^ 1 * dn 1 (PowerSeries.mk a))
      + C (-2652740 : ℚ) * (X ^ 2 * dn 1 (PowerSeries.mk a))
      + C (8327734 : ℚ) * (X ^ 3 * dn 1 (PowerSeries.mk a))
      + C (-6808548 : ℚ) * (X ^ 4 * dn 1 (PowerSeries.mk a))
      + C (-3547748 : ℚ) * (X ^ 5 * dn 1 (PowerSeries.mk a))
      + C (3239652 : ℚ) * (X ^ 6 * dn 1 (PowerSeries.mk a))
      + C (563862 : ℚ) * (X ^ 0 * dn 0 (PowerSeries.mk a))
      + C (-7579320 : ℚ) * (X ^ 1 * dn 0 (PowerSeries.mk a))
      + C (27478376 : ℚ) * (X ^ 2 * dn 0 (PowerSeries.mk a))
      + C (-33108972 : ℚ) * (X ^ 3 * dn 0 (PowerSeries.mk a))
      + C (10369488 : ℚ) * (X ^ 4 * dn 0 (PowerSeries.mk a))
      + C (997308 : ℚ) * (X ^ 5 * dn 0 (PowerSeries.mk a))
      - (C (563862 : ℚ) * X ^ 0 + C (-6768780 : ℚ) * X ^ 1 + C (19419476 : ℚ) * X ^ 2
        + C (-14661846 : ℚ) * X ^ 3 + C (456300 : ℚ) * X ^ 4) = 0 := by
  have h := hT
  simp only [dn0, dn1, dn2, dn3]
  simp only [map_ofNat, map_neg, map_one]
  linear_combination h


lemma hrec (N : ℕ) :
    (14681 * ((N : ℚ) + 5) ^ 2 + 231997 * ((N : ℚ) + 5) + 563862) * a (N + 5)
      + (14681 * ((N : ℚ) + 5) ^ 2 - 2696783 * ((N : ℚ) + 5) - 4897218) * a (N + 4)
      + (-888761 * ((N : ℚ) + 5) ^ 2 + 12771539 * ((N : ℚ) + 5) + 5490342) * a (N + 3)
      + (3270446 * ((N : ℚ) + 5) ^ 2 - 29701670 * ((N : ℚ) + 5) + 26562024) * a (N + 2)
      + (-3817006 * ((N : ℚ) + 5) ^ 2 + 30805306 * ((N : ℚ) + 5) - 51779640) * a (N + 1)
      + (1029912 * ((N : ℚ) + 5) ^ 2 - 8089380 * ((N : ℚ) + 5) + 15696408) * a N = 0 := by
  have h := congrArg (coeff (N + 5)) hTC
  have e0_2 := coeff_term a 0 2 2 (N + 5) rfl (by omega)
  have e1_2 := coeff_term a 1 2 3 (N + 5) rfl (by omega)
  have e2_2 := coeff_term a 2 2 4 (N + 5) rfl (by omega)
  have e3_2 := coeff_term a 3 2 5 (N + 5) rfl (by omega)
  have e4_2 := coeff_term a 4 2 6 (N + 5) rfl (by omega)
  have e5_2 := coeff_term a 5 2 7 (N + 5) rfl (by omega)
  have e0_1 := coeff_term a 0 1 1 (N + 5) rfl (by omega)
  have e1_1 := coeff_term a 1 1 2 (N + 5) rfl (by omega)
  have e2_1 := coeff_term a 2 1 3 (N + 5) rfl (by omega)
  have e3_1 := coeff_term a 3 1 4 (N + 5) rfl (by omega)
  have e4_1 := coeff_term a 4 1 5 (N + 5) rfl (by omega)
  have e5_1 := coeff_term a 5 1 6 (N + 5) rfl (by omega)
  have e0_0 := coeff_term a 0 0 0 (N + 5) rfl (by omega)
  have e1_0 := coeff_term a 1 0 1 (N + 5) rfl (by omega)
  have e2_0 := coeff_term a 2 0 2 (N + 5) rfl (by omega)
  have e3_0 := coeff_term a 3 0 3 (N + 5) rfl (by omega)
  have e4_0 := coeff_term a 4 0 4 (N + 5) rfl (by omega)
  have e5_0 := coeff_term a 5 0 5 (N + 5) rfl (by omega)
  have s0 : coeff (N + 5) (X ^ 0 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s1 : coeff (N + 5) (X ^ 1 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s2 : coeff (N + 5) (X ^ 2 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s3 : coeff (N + 5) (X ^ 3 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s4 : coeff (N + 5) (X ^ 4 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have t1 : N + 5 - 1 = N + 4 := by omega
  have t2 : N + 5 - 2 = N + 3 := by omega
  have t3 : N + 5 - 3 = N + 2 := by omega
  have t4 : N + 5 - 4 = N + 1 := by omega
  have t5 : N + 5 - 5 = N := by omega
  simp only [LinearMap.map_add, LinearMap.map_sub, coeff_C_mul, e0_2, e1_2, e2_2, e3_2, e4_2, e5_2, e0_1, e1_1, e2_1, e3_1, e4_1, e5_1, e0_0, e1_0, e2_0, e3_0, e4_0, e5_0, s0, s1, s2, s3, s4, LinearMap.map_zero,
    mul_zero, sub_zero, add_zero] at h
  simp only [t1, t2, t3, t4, t5, Nat.sub_zero, df1, df2, df3, Nat.descFactorial_zero, Nat.cast_one,
    mul_one] at h
  push_cast at h
  linear_combination h

end OMA.P165540

theorem OMA.solution : type_of% @OMA.S_oeis_a165540.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 5 := ⟨n - 5, by omega⟩
  have h := OMA.P165540.hrec N
  have t1 : N + 5 - 1 = N + 4 := by omega
  have t2 : N + 5 - 2 = N + 3 := by omega
  have t3 : N + 5 - 3 = N + 2 := by omega
  have t4 : N + 5 - 4 = N + 1 := by omega
  have t5 : N + 5 - 5 = N := by omega
  simp only [t1, t2, t3, t4, t5]
  push_cast
  linear_combination h
