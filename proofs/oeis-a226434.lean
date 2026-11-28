import OMAStatements.S_oeis_a226434
import Mathlib

namespace OMA.P226434

open PowerSeries OMA.S_oeis_a226434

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
noncomputable def F : PowerSeries ℚ := ((-1 + 10 * X - 34 * X ^ 2 + 46 * X ^ 3 - 25 * X ^ 4 + 8 * X ^ 5) + (1 - 8 * X + 20 * X ^ 2 - 18 * X ^ 3 + 9 * X ^ 4 - 4 * X ^ 5) * S) * (2 - 12 * X + 18 * X ^ 2 - 8 * X ^ 3 : PowerSeries ℚ)⁻¹

lemma hD0 : constantCoeff (2 - 12 * X + 18 * X ^ 2 - 8 * X ^ 3 : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hF : (2 - 12 * X + 18 * X ^ 2 - 8 * X ^ 3) * F = (-1 + 10 * X - 34 * X ^ 2 + 46 * X ^ 3 - 25 * X ^ 4 + 8 * X ^ 5) + (1 - 8 * X + 20 * X ^ 2 - 18 * X ^ 3 + 9 * X ^ 4 - 4 * X ^ 5) * S := by
  unfold F
  rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ hD0, mul_one]

lemma a_eq (j : ℕ) : a j = coeff (j + 2) F := by
  unfold a F
  congr 1
  try ring


lemma hconj : constantCoeff ((-1 + 10 * X - 34 * X ^ 2 + 46 * X ^ 3 - 25 * X ^ 4 + 8 * X ^ 5) - (1 - 8 * X + 20 * X ^ 2 - 18 * X ^ 3 + 9 * X ^ 4 - 4 * X ^ 5) * S : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hFX : F = X ^ 2 * ((-4 * X ^ 2 + 52 * X ^ 3 - 260 * X ^ 4 + 632 * X ^ 5 - 800 * X ^ 6 + 572 * X ^ 7 - 240 * X ^ 8 + 64 * X ^ 9) * ((-1 + 10 * X - 34 * X ^ 2 + 46 * X ^ 3 - 25 * X ^ 4 + 8 * X ^ 5) - (1 - 8 * X + 20 * X ^ 2 - 18 * X ^ 3 + 9 * X ^ 4 - 4 * X ^ 5) * S : PowerSeries ℚ)⁻¹ * (2 - 12 * X + 18 * X ^ 2 - 8 * X ^ 3 : PowerSeries ℚ)⁻¹) := by
  have h1 := PowerSeries.mul_inv_cancel _ hconj
  have h2 := hS
  unfold F
  unfold R at h2
  have key : ((-1 + 10 * X - 34 * X ^ 2 + 46 * X ^ 3 - 25 * X ^ 4 + 8 * X ^ 5) + (1 - 8 * X + 20 * X ^ 2 - 18 * X ^ 3 + 9 * X ^ 4 - 4 * X ^ 5) * S) = X ^ 2 * ((-4 * X ^ 2 + 52 * X ^ 3 - 260 * X ^ 4 + 632 * X ^ 5 - 800 * X ^ 6 + 572 * X ^ 7 - 240 * X ^ 8 + 64 * X ^ 9) * ((-1 + 10 * X - 34 * X ^ 2 + 46 * X ^ 3 - 25 * X ^ 4 + 8 * X ^ 5) - (1 - 8 * X + 20 * X ^ 2 - 18 * X ^ 3 + 9 * X ^ 4 - 4 * X ^ 5) * S : PowerSeries ℚ)⁻¹) := by
    linear_combination (-((-1 + 10 * X - 34 * X ^ 2 + 46 * X ^ 3 - 25 * X ^ 4 + 8 * X ^ 5) + (1 - 8 * X + 20 * X ^ 2 - 18 * X ^ 3 + 9 * X ^ 4 - 4 * X ^ 5) * S)) * h1
      + (-((1 - 8 * X + 20 * X ^ 2 - 18 * X ^ 3 + 9 * X ^ 4 - 4 * X ^ 5 : PowerSeries ℚ) ^ 2) * ((-1 + 10 * X - 34 * X ^ 2 + 46 * X ^ 3 - 25 * X ^ 4 + 8 * X ^ 5) - (1 - 8 * X + 20 * X ^ 2 - 18 * X ^ 3 + 9 * X ^ 4 - 4 * X ^ 5) * S : PowerSeries ℚ)⁻¹) * h2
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

lemma hG : X ^ 2 * (2 - 12 * X + 18 * X ^ 2 - 8 * X ^ 3) * G = (-1 + 10 * X - 34 * X ^ 2 + 46 * X ^ 3 - 25 * X ^ 4 + 8 * X ^ 5) + (1 - 8 * X + 20 * X ^ 2 - 18 * X ^ 3 + 9 * X ^ 4 - 4 * X ^ 5) * S := by
  have e : X ^ 2 * (2 - 12 * X + 18 * X ^ 2 - 8 * X ^ 3) * G = (2 - 12 * X + 18 * X ^ 2 - 8 * X ^ 3) * (X ^ 2 * G) := by ring
  rw [e, hGF]
  exact hF

lemma dP : derivative ℚ (-1 + 10 * X - 34 * X ^ 2 + 46 * X ^ 3 - 25 * X ^ 4 + 8 * X ^ 5 : PowerSeries ℚ) = 10 - 68 * X + 138 * X ^ 2 - 100 * X ^ 3 + 40 * X ^ 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dQ : derivative ℚ (1 - 8 * X + 20 * X ^ 2 - 18 * X ^ 3 + 9 * X ^ 4 - 4 * X ^ 5 : PowerSeries ℚ) = -8 + 40 * X - 54 * X ^ 2 + 36 * X ^ 3 - 20 * X ^ 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dDl : derivative ℚ (1 - 4 * X : PowerSeries ℚ) = -4 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dD : derivative ℚ (X ^ 2 * (2 - 12 * X + 18 * X ^ 2 - 8 * X ^ 3) : PowerSeries ℚ) = 4 * X - 36 * X ^ 2 + 72 * X ^ 3 - 40 * X ^ 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring


lemma hE0 : (4 * X ^ 2 - 72 * X ^ 3 + 532 * X ^ 4 - 2088 * X ^ 5 + 4740 * X ^ 6 - 6464 * X ^ 7 + 5508 * X ^ 8 - 3120 * X ^ 9 + 1216 * X ^ 10 - 256 * X ^ 11) * derivative ℚ G + (8 * X - 128 * X ^ 2 + 832 * X ^ 3 - 2848 * X ^ 4 + 5576 * X ^ 5 - 6232 * X ^ 6 + 3360 * X ^ 7 - 120 * X ^ 8 - 576 * X ^ 9 + 128 * X ^ 10) * G = 16 * X ^ 3 - 212 * X ^ 4 + 1104 * X ^ 5 - 2864 * X ^ 6 + 3936 * X ^ 7 - 2908 * X ^ 8 + 912 * X ^ 9 - 128 * X ^ 10 := by
  have h := ode S R (X ^ 2 * (2 - 12 * X + 18 * X ^ 2 - 8 * X ^ 3)) (-1 + 10 * X - 34 * X ^ 2 + 46 * X ^ 3 - 25 * X ^ 4 + 8 * X ^ 5) (1 - 8 * X + 20 * X ^ 2 - 18 * X ^ 3 + 9 * X ^ 4 - 4 * X ^ 5) G hS hG
  rw [dP, dQ, dD] at h
  unfold R at h
  rw [dDl] at h
  linear_combination h

lemma hE1 : (4 * X ^ 2 - 72 * X ^ 3 + 532 * X ^ 4 - 2088 * X ^ 5 + 4740 * X ^ 6 - 6464 * X ^ 7 + 5508 * X ^ 8 - 3120 * X ^ 9 + 1216 * X ^ 10 - 256 * X ^ 11) * derivative ℚ (derivative ℚ G) + (16 * X - 344 * X ^ 2 + 2960 * X ^ 3 - 13288 * X ^ 4 + 34016 * X ^ 5 - 51480 * X ^ 6 + 47424 * X ^ 7 - 28200 * X ^ 8 + 11584 * X ^ 9 - 2688 * X ^ 10) * derivative ℚ G + (8 - 256 * X + 2496 * X ^ 2 - 11392 * X ^ 3 + 27880 * X ^ 4 - 37392 * X ^ 5 + 23520 * X ^ 6 - 960 * X ^ 7 - 5184 * X ^ 8 + 1280 * X ^ 9) * G
    = 48 * X ^ 2 - 848 * X ^ 3 + 5520 * X ^ 4 - 17184 * X ^ 5 + 27552 * X ^ 6 - 23264 * X ^ 7 + 8208 * X ^ 8 - 1280 * X ^ 9 := by
  have h := congrArg (derivative ℚ) hE0
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero] at h
  push_cast at h
  linear_combination h


lemma hu : (4 - 72 * X + 532 * X ^ 2 - 2088 * X ^ 3 + 4740 * X ^ 4 - 6464 * X ^ 5 + 5508 * X ^ 6 - 3120 * X ^ 7 + 1216 * X ^ 8 - 256 * X ^ 9 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma hT : (95 * X ^ 2 + 95 * X ^ 3 - 6403 * X ^ 4 + 21565 * X ^ 5 - 10184 * X ^ 6 - 19760 * X ^ 7 + 14592 * X ^ 8) * derivative ℚ (derivative ℚ G) + (822 * X - 16136 * X ^ 2 + 92480 * X ^ 3 - 203928 * X ^ 4 + 186098 * X ^ 5 - 128456 * X ^ 6 + 69120 * X ^ 7) * derivative ℚ G + (1074 - 31074 * X + 163312 * X ^ 2 - 274068 * X ^ 3 + 156132 * X ^ 4 + 52472 * X ^ 5 - 30912 * X ^ 6) * G - (2908 * X ^ 2 - 50826 * X ^ 3 + 153750 * X ^ 4 - 114464 * X ^ 5 + 30912 * X ^ 6) = 0 := by
  have hc : (X ^ 2 * (4 - 72 * X + 532 * X ^ 2 - 2088 * X ^ 3 + 4740 * X ^ 4 - 6464 * X ^ 5 + 5508 * X ^ 6 - 3120 * X ^ 7 + 1216 * X ^ 8 - 256 * X ^ 9) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu
  have hm : (X ^ 2 * (4 - 72 * X + 532 * X ^ 2 - 2088 * X ^ 3 + 4740 * X ^ 4 - 6464 * X ^ 5 + 5508 * X ^ 6 - 3120 * X ^ 7 + 1216 * X ^ 8 - 256 * X ^ 9)) ^ 2 * ((95 * X ^ 2 + 95 * X ^ 3 - 6403 * X ^ 4 + 21565 * X ^ 5 - 10184 * X ^ 6 - 19760 * X ^ 7 + 14592 * X ^ 8) * derivative ℚ (derivative ℚ G) + (822 * X - 16136 * X ^ 2 + 92480 * X ^ 3 - 203928 * X ^ 4 + 186098 * X ^ 5 - 128456 * X ^ 6 + 69120 * X ^ 7) * derivative ℚ G + (1074 - 31074 * X + 163312 * X ^ 2 - 274068 * X ^ 3 + 156132 * X ^ 4 + 52472 * X ^ 5 - 30912 * X ^ 6) * G - (2908 * X ^ 2 - 50826 * X ^ 3 + 153750 * X ^ 4 - 114464 * X ^ 5 + 30912 * X ^ 6)) = 0 := by
    linear_combination (1768 * X ^ 3 - 92568 * X ^ 4 + 1822944 * X ^ 5 - 19341472 * X ^ 6 + 126779840 * X ^ 7 - 547742384 * X ^ 8 + 1609376208 * X ^ 9 - 3254562528 * X ^ 10 + 4522063128 * X ^ 11 - 4250072248 * X ^ 12 + 2587758480 * X ^ 13 - 872519040 * X ^ 14 - 13308416 * X ^ 15 + 193521664 * X ^ 16 - 105213952 * X ^ 17 + 21528576 * X ^ 18) * hE0 + (380 * X ^ 4 - 6460 * X ^ 5 + 18088 * X ^ 6 + 399456 * X ^ 7 - 4747872 * X ^ 8 + 25332472 * X ^ 9 - 79405560 * X ^ 10 + 153535200 * X ^ 11 - 174095100 * X ^ 12 + 80547460 * X ^ 13 + 65708080 * X ^ 14 - 143524480 * X ^ 15 + 124119552 * X ^ 16 - 66948096 * X ^ 17 + 22802432 * X ^ 18 - 3735552 * X ^ 19) * hE1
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


lemma hTC : C (95 : ℚ) * (X ^ 2 * dn 2 (PowerSeries.mk a))
      + C (95 : ℚ) * (X ^ 3 * dn 2 (PowerSeries.mk a))
      + C (-6403 : ℚ) * (X ^ 4 * dn 2 (PowerSeries.mk a))
      + C (21565 : ℚ) * (X ^ 5 * dn 2 (PowerSeries.mk a))
      + C (-10184 : ℚ) * (X ^ 6 * dn 2 (PowerSeries.mk a))
      + C (-19760 : ℚ) * (X ^ 7 * dn 2 (PowerSeries.mk a))
      + C (14592 : ℚ) * (X ^ 8 * dn 2 (PowerSeries.mk a))
      + C (822 : ℚ) * (X ^ 1 * dn 1 (PowerSeries.mk a))
      + C (-16136 : ℚ) * (X ^ 2 * dn 1 (PowerSeries.mk a))
      + C (92480 : ℚ) * (X ^ 3 * dn 1 (PowerSeries.mk a))
      + C (-203928 : ℚ) * (X ^ 4 * dn 1 (PowerSeries.mk a))
      + C (186098 : ℚ) * (X ^ 5 * dn 1 (PowerSeries.mk a))
      + C (-128456 : ℚ) * (X ^ 6 * dn 1 (PowerSeries.mk a))
      + C (69120 : ℚ) * (X ^ 7 * dn 1 (PowerSeries.mk a))
      + C (1074 : ℚ) * (X ^ 0 * dn 0 (PowerSeries.mk a))
      + C (-31074 : ℚ) * (X ^ 1 * dn 0 (PowerSeries.mk a))
      + C (163312 : ℚ) * (X ^ 2 * dn 0 (PowerSeries.mk a))
      + C (-274068 : ℚ) * (X ^ 3 * dn 0 (PowerSeries.mk a))
      + C (156132 : ℚ) * (X ^ 4 * dn 0 (PowerSeries.mk a))
      + C (52472 : ℚ) * (X ^ 5 * dn 0 (PowerSeries.mk a))
      + C (-30912 : ℚ) * (X ^ 6 * dn 0 (PowerSeries.mk a))
      - (C (2908 : ℚ) * X ^ 2 + C (-50826 : ℚ) * X ^ 3 + C (153750 : ℚ) * X ^ 4
        + C (-114464 : ℚ) * X ^ 5 + C (30912 : ℚ) * X ^ 6) = 0 := by
  have h := hT
  simp only [dn0, dn1, dn2, dn3]
  simp only [map_ofNat, map_neg, map_one]
  linear_combination h


lemma hrec (N : ℕ) :
    (95 * ((N : ℚ) + 7) ^ 2 + 727 * ((N : ℚ) + 7) + 1074) * a (N + 7)
      + (95 * ((N : ℚ) + 7) ^ 2 - 16421 * ((N : ℚ) + 7) - 14748) * a (N + 6)
      + (-6403 * ((N : ℚ) + 7) ^ 2 + 124495 * ((N : ℚ) + 7) - 60066) * a (N + 5)
      + (21565 * ((N : ℚ) + 7) ^ 2 - 354883 * ((N : ℚ) + 7) + 596496) * a (N + 4)
      + (-10184 * ((N : ℚ) + 7) ^ 2 + 277754 * ((N : ℚ) + 7) - 791940) * a (N + 3)
      + (-19760 * ((N : ℚ) + 7) ^ 2 + 88904 * ((N : ℚ) + 7) + 101952) * a (N + 2)
      + (14592 * ((N : ℚ) + 7) ^ 2 - 120576 * ((N : ℚ) + 7) + 167232) * a (N + 1) = 0 := by
  have h := congrArg (coeff (N + 7)) hTC
  have e0_2 := coeff_term a 0 2 2 (N + 7) rfl (by omega)
  have e1_2 := coeff_term a 1 2 3 (N + 7) rfl (by omega)
  have e2_2 := coeff_term a 2 2 4 (N + 7) rfl (by omega)
  have e3_2 := coeff_term a 3 2 5 (N + 7) rfl (by omega)
  have e4_2 := coeff_term a 4 2 6 (N + 7) rfl (by omega)
  have e5_2 := coeff_term a 5 2 7 (N + 7) rfl (by omega)
  have e6_2 := coeff_term a 6 2 8 (N + 7) rfl (by omega)
  have e0_1 := coeff_term a 0 1 1 (N + 7) rfl (by omega)
  have e1_1 := coeff_term a 1 1 2 (N + 7) rfl (by omega)
  have e2_1 := coeff_term a 2 1 3 (N + 7) rfl (by omega)
  have e3_1 := coeff_term a 3 1 4 (N + 7) rfl (by omega)
  have e4_1 := coeff_term a 4 1 5 (N + 7) rfl (by omega)
  have e5_1 := coeff_term a 5 1 6 (N + 7) rfl (by omega)
  have e6_1 := coeff_term a 6 1 7 (N + 7) rfl (by omega)
  have e0_0 := coeff_term a 0 0 0 (N + 7) rfl (by omega)
  have e1_0 := coeff_term a 1 0 1 (N + 7) rfl (by omega)
  have e2_0 := coeff_term a 2 0 2 (N + 7) rfl (by omega)
  have e3_0 := coeff_term a 3 0 3 (N + 7) rfl (by omega)
  have e4_0 := coeff_term a 4 0 4 (N + 7) rfl (by omega)
  have e5_0 := coeff_term a 5 0 5 (N + 7) rfl (by omega)
  have e6_0 := coeff_term a 6 0 6 (N + 7) rfl (by omega)
  have s2 : coeff (N + 7) (X ^ 2 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s3 : coeff (N + 7) (X ^ 3 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s4 : coeff (N + 7) (X ^ 4 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s5 : coeff (N + 7) (X ^ 5 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s6 : coeff (N + 7) (X ^ 6 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have t1 : N + 7 - 1 = N + 6 := by omega
  have t2 : N + 7 - 2 = N + 5 := by omega
  have t3 : N + 7 - 3 = N + 4 := by omega
  have t4 : N + 7 - 4 = N + 3 := by omega
  have t5 : N + 7 - 5 = N + 2 := by omega
  have t6 : N + 7 - 6 = N + 1 := by omega
  simp only [LinearMap.map_add, LinearMap.map_sub, coeff_C_mul, e0_2, e1_2, e2_2, e3_2, e4_2, e5_2, e6_2, e0_1, e1_1, e2_1, e3_1, e4_1, e5_1, e6_1, e0_0, e1_0, e2_0, e3_0, e4_0, e5_0, e6_0, s2, s3, s4, s5, s6, LinearMap.map_zero,
    mul_zero, sub_zero, add_zero] at h
  simp only [t1, t2, t3, t4, t5, t6, Nat.sub_zero, df1, df2, df3, Nat.descFactorial_zero, Nat.cast_one,
    mul_one] at h
  push_cast at h
  linear_combination h

end OMA.P226434

theorem OMA.solution : type_of% @OMA.S_oeis_a226434.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 7 := ⟨n - 7, by omega⟩
  have h := OMA.P226434.hrec N
  have t1 : N + 7 - 1 = N + 6 := by omega
  have t2 : N + 7 - 2 = N + 5 := by omega
  have t3 : N + 7 - 3 = N + 4 := by omega
  have t4 : N + 7 - 4 = N + 3 := by omega
  have t5 : N + 7 - 5 = N + 2 := by omega
  have t6 : N + 7 - 6 = N + 1 := by omega
  simp only [t1, t2, t3, t4, t5, t6]
  push_cast
  linear_combination h
