import OMAStatements.S_oeis_a126322
import Mathlib

namespace OMA.P126322

open PowerSeries OMA.S_oeis_a126322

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
noncomputable def F : PowerSeries ℚ := ((1 - 6 * X + 18 * X ^ 2 - 27 * X ^ 3) + (-1 + 3 * X - 9 * X ^ 2) * S) * (18 : PowerSeries ℚ)⁻¹

lemma hD0 : constantCoeff (18 : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hF : (18) * F = (1 - 6 * X + 18 * X ^ 2 - 27 * X ^ 3) + (-1 + 3 * X - 9 * X ^ 2) * S := by
  unfold F
  rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ hD0, mul_one]

lemma a_eq (j : ℕ) : a j = coeff (j + 4) F := by
  unfold a F
  congr 1
  try ring


lemma hconj : constantCoeff ((1 - 6 * X + 18 * X ^ 2 - 27 * X ^ 3) - (-1 + 3 * X - 9 * X ^ 2) * S : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hFX : F = X ^ 4 * ((36 - 216 * X + 972 * X ^ 2 - 1944 * X ^ 3 + 2916 * X ^ 4) * ((1 - 6 * X + 18 * X ^ 2 - 27 * X ^ 3) - (-1 + 3 * X - 9 * X ^ 2) * S : PowerSeries ℚ)⁻¹ * (18 : PowerSeries ℚ)⁻¹) := by
  have h1 := PowerSeries.mul_inv_cancel _ hconj
  have h2 := hS
  unfold F
  unfold R at h2
  have key : ((1 - 6 * X + 18 * X ^ 2 - 27 * X ^ 3) + (-1 + 3 * X - 9 * X ^ 2) * S) = X ^ 4 * ((36 - 216 * X + 972 * X ^ 2 - 1944 * X ^ 3 + 2916 * X ^ 4) * ((1 - 6 * X + 18 * X ^ 2 - 27 * X ^ 3) - (-1 + 3 * X - 9 * X ^ 2) * S : PowerSeries ℚ)⁻¹) := by
    linear_combination (-((1 - 6 * X + 18 * X ^ 2 - 27 * X ^ 3) + (-1 + 3 * X - 9 * X ^ 2) * S)) * h1
      + (-((-1 + 3 * X - 9 * X ^ 2 : PowerSeries ℚ) ^ 2) * ((1 - 6 * X + 18 * X ^ 2 - 27 * X ^ 3) - (-1 + 3 * X - 9 * X ^ 2) * S : PowerSeries ℚ)⁻¹) * h2
  rw [key]
  ring

lemma hGF : X ^ 4 * G = F := by
  ext j
  rw [hFX, coeff_X_pow_mul', coeff_X_pow_mul']
  by_cases hj : 4 ≤ j
  · rw [if_pos hj, if_pos hj, G, coeff_mk, a_eq, hFX]
    have e : j - 4 + 4 = j := by omega
    rw [e, coeff_X_pow_mul', if_pos hj]
  · rw [if_neg hj, if_neg hj]

lemma hG : X ^ 4 * (18) * G = (1 - 6 * X + 18 * X ^ 2 - 27 * X ^ 3) + (-1 + 3 * X - 9 * X ^ 2) * S := by
  have e : X ^ 4 * (18) * G = (18) * (X ^ 4 * G) := by ring
  rw [e, hGF]
  exact hF

lemma dP : derivative ℚ (1 - 6 * X + 18 * X ^ 2 - 27 * X ^ 3 : PowerSeries ℚ) = -6 + 36 * X - 81 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dQ : derivative ℚ (-1 + 3 * X - 9 * X ^ 2 : PowerSeries ℚ) = 3 - 18 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dDl : derivative ℚ (1 - 6 * X + 9 * X ^ 2 - 36 * X ^ 4 : PowerSeries ℚ) = -6 + 18 * X - 144 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dD : derivative ℚ (X ^ 4 * (18) : PowerSeries ℚ) = 72 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring


lemma hE0 : (-36 * X ^ 4 + 324 * X ^ 5 - 1296 * X ^ 6 + 2916 * X ^ 7 - 1620 * X ^ 8 - 3888 * X ^ 9 + 11664 * X ^ 10) * derivative ℚ G + (-144 * X ^ 3 + 1080 * X ^ 4 - 3240 * X ^ 5 + 4860 * X ^ 6 - 324 * X ^ 7 - 3888 * X ^ 8) * G = -144 * X ^ 3 + 1080 * X ^ 4 - 5184 * X ^ 5 + 13608 * X ^ 6 - 23328 * X ^ 7 + 17496 * X ^ 8 := by
  have h := ode S R (X ^ 4 * (18)) (1 - 6 * X + 18 * X ^ 2 - 27 * X ^ 3) (-1 + 3 * X - 9 * X ^ 2) G hS hG
  rw [dP, dQ, dD] at h
  unfold R at h
  rw [dDl] at h
  linear_combination h

lemma hE1 : (-36 * X ^ 4 + 324 * X ^ 5 - 1296 * X ^ 6 + 2916 * X ^ 7 - 1620 * X ^ 8 - 3888 * X ^ 9 + 11664 * X ^ 10) * derivative ℚ (derivative ℚ G) + (-288 * X ^ 3 + 2700 * X ^ 4 - 11016 * X ^ 5 + 25272 * X ^ 6 - 13284 * X ^ 7 - 38880 * X ^ 8 + 116640 * X ^ 9) * derivative ℚ G + (-432 * X ^ 2 + 4320 * X ^ 3 - 16200 * X ^ 4 + 29160 * X ^ 5 - 2268 * X ^ 6 - 31104 * X ^ 7) * G
    = -432 * X ^ 2 + 4320 * X ^ 3 - 25920 * X ^ 4 + 81648 * X ^ 5 - 163296 * X ^ 6 + 139968 * X ^ 7 := by
  have h := congrArg (derivative ℚ) hE0
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero] at h
  push_cast at h
  linear_combination h

lemma hE2 : (-36 * X ^ 4 + 324 * X ^ 5 - 1296 * X ^ 6 + 2916 * X ^ 7 - 1620 * X ^ 8 - 3888 * X ^ 9 + 11664 * X ^ 10) * derivative ℚ (derivative ℚ (derivative ℚ G)) + (-432 * X ^ 3 + 4320 * X ^ 4 - 18792 * X ^ 5 + 45684 * X ^ 6 - 26244 * X ^ 7 - 73872 * X ^ 8 + 233280 * X ^ 9) * derivative ℚ (derivative ℚ G) + (-1296 * X ^ 2 + 15120 * X ^ 3 - 71280 * X ^ 4 + 180792 * X ^ 5 - 95256 * X ^ 6 - 342144 * X ^ 7 + 1049760 * X ^ 8) * derivative ℚ G + (-864 * X + 12960 * X ^ 2 - 64800 * X ^ 3 + 145800 * X ^ 4 - 13608 * X ^ 5 - 217728 * X ^ 6) * G
    = -864 * X + 12960 * X ^ 2 - 103680 * X ^ 3 + 408240 * X ^ 4 - 979776 * X ^ 5 + 979776 * X ^ 6 := by
  have h := congrArg (derivative ℚ) hE1
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero] at h
  push_cast at h
  linear_combination h


lemma hu : (-36 + 324 * X - 1296 * X ^ 2 + 2916 * X ^ 3 - 1620 * X ^ 4 - 3888 * X ^ 5 + 11664 * X ^ 6 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma hT : (25 * X ^ 3 - 150 * X ^ 4 + 225 * X ^ 5 - 900 * X ^ 7) * derivative ℚ (derivative ℚ (derivative ℚ G)) + (405 * X ^ 2 - 2655 * X ^ 3 + 4320 * X ^ 4 - 19980 * X ^ 6) * derivative ℚ (derivative ℚ G) + (2412 * X - 15822 * X ^ 2 + 24138 * X ^ 3 - 123012 * X ^ 5) * derivative ℚ G + (4548 - 24156 * X + 11880 * X ^ 2 + 29484 * X ^ 3) * G - (4548 - 24156 * X + 103518 * X ^ 2 - 132678 * X ^ 3) = 0 := by
  have hc : (X ^ 4 * (-36 + 324 * X - 1296 * X ^ 2 + 2916 * X ^ 3 - 1620 * X ^ 4 - 3888 * X ^ 5 + 11664 * X ^ 6) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu
  have hm : (X ^ 4 * (-36 + 324 * X - 1296 * X ^ 2 + 2916 * X ^ 3 - 1620 * X ^ 4 - 3888 * X ^ 5 + 11664 * X ^ 6)) ^ 3 * ((25 * X ^ 3 - 150 * X ^ 4 + 225 * X ^ 5 - 900 * X ^ 7) * derivative ℚ (derivative ℚ (derivative ℚ G)) + (405 * X ^ 2 - 2655 * X ^ 3 + 4320 * X ^ 4 - 19980 * X ^ 6) * derivative ℚ (derivative ℚ G) + (2412 * X - 15822 * X ^ 2 + 24138 * X ^ 3 - 123012 * X ^ 5) * derivative ℚ G + (4548 - 24156 * X + 11880 * X ^ 2 + 29484 * X ^ 3) * G - (4548 - 24156 * X + 103518 * X ^ 2 - 132678 * X ^ 3)) = 0 := by
    linear_combination (870912 * X ^ 9 - 19910448 * X ^ 10 + 213684480 * X ^ 11 - 1436246640 * X ^ 12 + 6652854000 * X ^ 13 - 21623901264 * X ^ 14 + 46551712176 * X ^ 15 - 46488096720 * X ^ 16 - 77599833840 * X ^ 17 + 406502763840 * X ^ 18 - 720007604208 * X ^ 19 + 318966636672 * X ^ 20 + 1184929197120 * X ^ 21 - 2579487068160 * X ^ 22 + 1338040892160 * X ^ 23 + 1688094701568 * X ^ 24 - 3021918077952 * X ^ 25) * hE0 + (136080 * X ^ 10 - 3168720 * X ^ 11 + 34117200 * X ^ 12 - 225698400 * X ^ 13 + 1007769600 * X ^ 14 - 3071597760 * X ^ 15 + 5851362240 * X ^ 16 - 3542940000 * X ^ 17 - 16179426000 * X ^ 18 + 56143789200 * X ^ 19 - 76626706320 * X ^ 20 - 170061120 * X ^ 21 + 173745777600 * X ^ 22 - 266429088000 * X ^ 23 + 71425670400 * X ^ 24 + 220399211520 * X ^ 25 - 269376814080 * X ^ 26) * hE1 + (32400 * X ^ 11 - 777600 * X ^ 12 + 8748000 * X ^ 13 - 61236000 * X ^ 14 + 293058000 * X ^ 15 - 976276800 * X ^ 16 + 2133637200 * X ^ 17 - 2125764000 * X ^ 18 - 3700404000 * X ^ 19 + 18895680000 * X ^ 20 - 32382471600 * X ^ 21 + 11904278400 * X ^ 22 + 57159432000 * X ^ 23 - 113374080000 * X ^ 24 + 51018336000 * X ^ 25 + 81629337600 * X ^ 26 - 122444006400 * X ^ 27) * hE2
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


lemma hTC : C (25 : ℚ) * (X ^ 3 * dn 3 (PowerSeries.mk a))
      + C (-150 : ℚ) * (X ^ 4 * dn 3 (PowerSeries.mk a))
      + C (225 : ℚ) * (X ^ 5 * dn 3 (PowerSeries.mk a))
      + C (-900 : ℚ) * (X ^ 7 * dn 3 (PowerSeries.mk a))
      + C (405 : ℚ) * (X ^ 2 * dn 2 (PowerSeries.mk a))
      + C (-2655 : ℚ) * (X ^ 3 * dn 2 (PowerSeries.mk a))
      + C (4320 : ℚ) * (X ^ 4 * dn 2 (PowerSeries.mk a))
      + C (-19980 : ℚ) * (X ^ 6 * dn 2 (PowerSeries.mk a))
      + C (2412 : ℚ) * (X ^ 1 * dn 1 (PowerSeries.mk a))
      + C (-15822 : ℚ) * (X ^ 2 * dn 1 (PowerSeries.mk a))
      + C (24138 : ℚ) * (X ^ 3 * dn 1 (PowerSeries.mk a))
      + C (-123012 : ℚ) * (X ^ 5 * dn 1 (PowerSeries.mk a))
      + C (4548 : ℚ) * (X ^ 0 * dn 0 (PowerSeries.mk a))
      + C (-24156 : ℚ) * (X ^ 1 * dn 0 (PowerSeries.mk a))
      + C (11880 : ℚ) * (X ^ 2 * dn 0 (PowerSeries.mk a))
      + C (29484 : ℚ) * (X ^ 3 * dn 0 (PowerSeries.mk a))
      - (C (4548 : ℚ) * X ^ 0 + C (-24156 : ℚ) * X ^ 1 + C (103518 : ℚ) * X ^ 2
        + C (-132678 : ℚ) * X ^ 3) = 0 := by
  have h := hT
  simp only [dn0, dn1, dn2, dn3]
  simp only [map_ofNat, map_neg, map_one]
  linear_combination h


lemma hrec (N : ℕ) :
    (25 * ((N : ℚ) + 4) ^ 3 + 330 * ((N : ℚ) + 4) ^ 2 + 2057 * ((N : ℚ) + 4) + 4548) * a (N + 4)
      + (-150 * ((N : ℚ) + 4) ^ 3 - 1755 * ((N : ℚ) + 4) ^ 2 - 9507 * ((N : ℚ) + 4) - 12744) * a (N + 3)
      + (225 * ((N : ℚ) + 4) ^ 3 + 2295 * ((N : ℚ) + 4) ^ 2 + 8388 * ((N : ℚ) + 4) - 15876) * a (N + 2)
      + (29484) * a (N + 1)
      + (-900 * ((N : ℚ) + 4) ^ 3 - 6480 * ((N : ℚ) + 4) ^ 2 - 9792 * ((N : ℚ) + 4) + 200448) * a N = 0 := by
  have h := congrArg (coeff (N + 4)) hTC
  have e0_3 := coeff_term a 0 3 3 (N + 4) rfl (by omega)
  have e1_3 := coeff_term a 1 3 4 (N + 4) rfl (by omega)
  have e2_3 := coeff_term a 2 3 5 (N + 4) rfl (by omega)
  have e4_3 := coeff_term a 4 3 7 (N + 4) rfl (by omega)
  have e0_2 := coeff_term a 0 2 2 (N + 4) rfl (by omega)
  have e1_2 := coeff_term a 1 2 3 (N + 4) rfl (by omega)
  have e2_2 := coeff_term a 2 2 4 (N + 4) rfl (by omega)
  have e4_2 := coeff_term a 4 2 6 (N + 4) rfl (by omega)
  have e0_1 := coeff_term a 0 1 1 (N + 4) rfl (by omega)
  have e1_1 := coeff_term a 1 1 2 (N + 4) rfl (by omega)
  have e2_1 := coeff_term a 2 1 3 (N + 4) rfl (by omega)
  have e4_1 := coeff_term a 4 1 5 (N + 4) rfl (by omega)
  have e0_0 := coeff_term a 0 0 0 (N + 4) rfl (by omega)
  have e1_0 := coeff_term a 1 0 1 (N + 4) rfl (by omega)
  have e2_0 := coeff_term a 2 0 2 (N + 4) rfl (by omega)
  have e3_0 := coeff_term a 3 0 3 (N + 4) rfl (by omega)
  have s0 : coeff (N + 4) (X ^ 0 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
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
  simp only [LinearMap.map_add, LinearMap.map_sub, coeff_C_mul, e0_3, e1_3, e2_3, e4_3, e0_2, e1_2, e2_2, e4_2, e0_1, e1_1, e2_1, e4_1, e0_0, e1_0, e2_0, e3_0, s0, s1, s2, s3, LinearMap.map_zero,
    mul_zero, sub_zero, add_zero] at h
  simp only [t1, t2, t3, t4, Nat.sub_zero, df1, df2, df3, Nat.descFactorial_zero, Nat.cast_one,
    mul_one] at h
  push_cast at h
  linear_combination h

end OMA.P126322

theorem OMA.solution : type_of% @OMA.S_oeis_a126322.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 4 := ⟨n - 4, by omega⟩
  have h := OMA.P126322.hrec N
  have t1 : N + 4 - 1 = N + 3 := by omega
  have t2 : N + 4 - 2 = N + 2 := by omega
  have t3 : N + 4 - 3 = N + 1 := by omega
  have t4 : N + 4 - 4 = N := by omega
  simp only [t1, t2, t3, t4]
  push_cast
  linear_combination h
