import OMAStatements.S_oeis_a228771
import Mathlib

namespace OMA.P228771

open PowerSeries OMA.S_oeis_a228771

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
noncomputable def F : PowerSeries ℚ := ((-1 + 9 * X - 27 * X ^ 2 + 35 * X ^ 3 - 28 * X ^ 4 + 8 * X ^ 5) + (1 - 7 * X + 15 * X ^ 2 - 13 * X ^ 3 + 6 * X ^ 4) * S) * (2 - 10 * X + 8 * X ^ 2 : PowerSeries ℚ)⁻¹

lemma hD0 : constantCoeff (2 - 10 * X + 8 * X ^ 2 : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hF : (2 - 10 * X + 8 * X ^ 2) * F = (-1 + 9 * X - 27 * X ^ 2 + 35 * X ^ 3 - 28 * X ^ 4 + 8 * X ^ 5) + (1 - 7 * X + 15 * X ^ 2 - 13 * X ^ 3 + 6 * X ^ 4) * S := by
  unfold F
  rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ hD0, mul_one]

lemma a_eq (j : ℕ) : a j = coeff (j + 2) F := by
  unfold a F
  congr 1
  try ring


lemma hconj : constantCoeff ((-1 + 9 * X - 27 * X ^ 2 + 35 * X ^ 3 - 28 * X ^ 4 + 8 * X ^ 5) - (1 - 7 * X + 15 * X ^ 2 - 13 * X ^ 3 + 6 * X ^ 4) * S : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hFX : F = X ^ 2 * ((-4 * X + 52 * X ^ 2 - 260 * X ^ 3 + 636 * X ^ 4 - 840 * X ^ 5 + 684 * X ^ 6 - 304 * X ^ 7 + 64 * X ^ 8) * ((-1 + 9 * X - 27 * X ^ 2 + 35 * X ^ 3 - 28 * X ^ 4 + 8 * X ^ 5) - (1 - 7 * X + 15 * X ^ 2 - 13 * X ^ 3 + 6 * X ^ 4) * S : PowerSeries ℚ)⁻¹ * (2 - 10 * X + 8 * X ^ 2 : PowerSeries ℚ)⁻¹) := by
  have h1 := PowerSeries.mul_inv_cancel _ hconj
  have h2 := hS
  unfold F
  unfold R at h2
  have key : ((-1 + 9 * X - 27 * X ^ 2 + 35 * X ^ 3 - 28 * X ^ 4 + 8 * X ^ 5) + (1 - 7 * X + 15 * X ^ 2 - 13 * X ^ 3 + 6 * X ^ 4) * S) = X ^ 2 * ((-4 * X + 52 * X ^ 2 - 260 * X ^ 3 + 636 * X ^ 4 - 840 * X ^ 5 + 684 * X ^ 6 - 304 * X ^ 7 + 64 * X ^ 8) * ((-1 + 9 * X - 27 * X ^ 2 + 35 * X ^ 3 - 28 * X ^ 4 + 8 * X ^ 5) - (1 - 7 * X + 15 * X ^ 2 - 13 * X ^ 3 + 6 * X ^ 4) * S : PowerSeries ℚ)⁻¹) := by
    linear_combination (-((-1 + 9 * X - 27 * X ^ 2 + 35 * X ^ 3 - 28 * X ^ 4 + 8 * X ^ 5) + (1 - 7 * X + 15 * X ^ 2 - 13 * X ^ 3 + 6 * X ^ 4) * S)) * h1
      + (-((1 - 7 * X + 15 * X ^ 2 - 13 * X ^ 3 + 6 * X ^ 4 : PowerSeries ℚ) ^ 2) * ((-1 + 9 * X - 27 * X ^ 2 + 35 * X ^ 3 - 28 * X ^ 4 + 8 * X ^ 5) - (1 - 7 * X + 15 * X ^ 2 - 13 * X ^ 3 + 6 * X ^ 4) * S : PowerSeries ℚ)⁻¹) * h2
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

lemma hG : X ^ 2 * (2 - 10 * X + 8 * X ^ 2) * G = (-1 + 9 * X - 27 * X ^ 2 + 35 * X ^ 3 - 28 * X ^ 4 + 8 * X ^ 5) + (1 - 7 * X + 15 * X ^ 2 - 13 * X ^ 3 + 6 * X ^ 4) * S := by
  have e : X ^ 2 * (2 - 10 * X + 8 * X ^ 2) * G = (2 - 10 * X + 8 * X ^ 2) * (X ^ 2 * G) := by ring
  rw [e, hGF]
  exact hF

lemma dP : derivative ℚ (-1 + 9 * X - 27 * X ^ 2 + 35 * X ^ 3 - 28 * X ^ 4 + 8 * X ^ 5 : PowerSeries ℚ) = 9 - 54 * X + 105 * X ^ 2 - 112 * X ^ 3 + 40 * X ^ 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dQ : derivative ℚ (1 - 7 * X + 15 * X ^ 2 - 13 * X ^ 3 + 6 * X ^ 4 : PowerSeries ℚ) = -7 + 30 * X - 39 * X ^ 2 + 24 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dDl : derivative ℚ (1 - 4 * X : PowerSeries ℚ) = -4 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dD : derivative ℚ (X ^ 2 * (2 - 10 * X + 8 * X ^ 2) : PowerSeries ℚ) = 4 * X - 30 * X ^ 2 + 32 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring


lemma hE0 : (4 * X ^ 2 - 64 * X ^ 3 + 408 * X ^ 4 - 1328 * X ^ 5 + 2380 * X ^ 6 - 2424 * X ^ 7 + 1408 * X ^ 8 - 384 * X ^ 9) * derivative ℚ G + (8 * X - 112 * X ^ 2 + 600 * X ^ 3 - 1528 * X ^ 4 + 1840 * X ^ 5 - 768 * X ^ 6 - 304 * X ^ 7 + 192 * X ^ 8) * G = 12 * X ^ 2 - 160 * X ^ 3 + 828 * X ^ 4 - 2064 * X ^ 5 + 2576 * X ^ 6 - 1752 * X ^ 7 + 672 * X ^ 8 - 192 * X ^ 9 := by
  have h := ode S R (X ^ 2 * (2 - 10 * X + 8 * X ^ 2)) (-1 + 9 * X - 27 * X ^ 2 + 35 * X ^ 3 - 28 * X ^ 4 + 8 * X ^ 5) (1 - 7 * X + 15 * X ^ 2 - 13 * X ^ 3 + 6 * X ^ 4) G hS hG
  rw [dP, dQ, dD] at h
  unfold R at h
  rw [dDl] at h
  linear_combination h

lemma hE1 : (4 * X ^ 2 - 64 * X ^ 3 + 408 * X ^ 4 - 1328 * X ^ 5 + 2380 * X ^ 6 - 2424 * X ^ 7 + 1408 * X ^ 8 - 384 * X ^ 9) * derivative ℚ (derivative ℚ G) + (16 * X - 304 * X ^ 2 + 2232 * X ^ 3 - 8168 * X ^ 4 + 16120 * X ^ 5 - 17736 * X ^ 6 + 10960 * X ^ 7 - 3264 * X ^ 8) * derivative ℚ G + (8 - 224 * X + 1800 * X ^ 2 - 6112 * X ^ 3 + 9200 * X ^ 4 - 4608 * X ^ 5 - 2128 * X ^ 6 + 1536 * X ^ 7) * G
    = 24 * X - 480 * X ^ 2 + 3312 * X ^ 3 - 10320 * X ^ 4 + 15456 * X ^ 5 - 12264 * X ^ 6 + 5376 * X ^ 7 - 1728 * X ^ 8 := by
  have h := congrArg (derivative ℚ) hE0
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero] at h
  push_cast at h
  linear_combination h


lemma hu : (4 - 64 * X + 408 * X ^ 2 - 1328 * X ^ 3 + 2380 * X ^ 4 - 2424 * X ^ 5 + 1408 * X ^ 6 - 384 * X ^ 7 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma hT : (-652 * X ^ 2 - 652 * X ^ 3 + 72365 * X ^ 4 - 410045 * X ^ 5 + 808312 * X ^ 6 - 469328 * X ^ 7) * derivative ℚ (derivative ℚ G) + (65363 * X - 727381 * X ^ 2 + 2923205 * X ^ 3 - 5279279 * X ^ 4 + 4680658 * X ^ 5 - 2061464 * X ^ 6) * derivative ℚ G + (134638 - 1178966 * X + 3196750 * X ^ 2 - 2488288 * X ^ 3 - 479776 * X ^ 4 + 913400 * X ^ 5) * G - (200001 * X - 1642287 * X ^ 2 + 4465368 * X ^ 3 - 4015548 * X ^ 4 + 2145732 * X ^ 5 - 1148064 * X ^ 6) = 0 := by
  have hc : (X ^ 2 * (4 - 64 * X + 408 * X ^ 2 - 1328 * X ^ 3 + 2380 * X ^ 4 - 2424 * X ^ 5 + 1408 * X ^ 6 - 384 * X ^ 7) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu
  have hm : (X ^ 2 * (4 - 64 * X + 408 * X ^ 2 - 1328 * X ^ 3 + 2380 * X ^ 4 - 2424 * X ^ 5 + 1408 * X ^ 6 - 384 * X ^ 7)) ^ 2 * ((-652 * X ^ 2 - 652 * X ^ 3 + 72365 * X ^ 4 - 410045 * X ^ 5 + 808312 * X ^ 6 - 469328 * X ^ 7) * derivative ℚ (derivative ℚ G) + (65363 * X - 727381 * X ^ 2 + 2923205 * X ^ 3 - 5279279 * X ^ 4 + 4680658 * X ^ 5 - 2061464 * X ^ 6) * derivative ℚ G + (134638 - 1178966 * X + 3196750 * X ^ 2 - 2488288 * X ^ 3 - 479776 * X ^ 4 + 913400 * X ^ 5) * G - (200001 * X - 1642287 * X ^ 2 + 4465368 * X ^ 3 - 4015548 * X ^ 4 + 2145732 * X ^ 5 - 1148064 * X ^ 6)) = 0 := by
    linear_combination (271884 * X ^ 3 - 7280532 * X ^ 4 + 85012524 * X ^ 5 - 567086340 * X ^ 6 + 2376869388 * X ^ 7 - 6474896508 * X ^ 8 + 11397937812 * X ^ 9 - 12208534572 * X ^ 10 + 6138482280 * X ^ 11 + 1824146688 * X ^ 12 - 4906889472 * X ^ 13 + 3082251264 * X ^ 14 - 740284416 * X ^ 15) * hE0 + (-2608 * X ^ 4 + 39120 * X ^ 5 + 65172 * X ^ 6 - 5671700 * X ^ 7 + 58315144 * X ^ 8 - 316979672 * X ^ 9 + 1077259180 * X ^ 10 - 2416911668 * X ^ 11 + 3643139512 * X ^ 12 - 3681480448 * X ^ 13 + 2433211648 * X ^ 14 - 971205632 * X ^ 15 + 180221952 * X ^ 16) * hE1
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


lemma hTC : C (-652 : ℚ) * (X ^ 2 * dn 2 (PowerSeries.mk a))
      + C (-652 : ℚ) * (X ^ 3 * dn 2 (PowerSeries.mk a))
      + C (72365 : ℚ) * (X ^ 4 * dn 2 (PowerSeries.mk a))
      + C (-410045 : ℚ) * (X ^ 5 * dn 2 (PowerSeries.mk a))
      + C (808312 : ℚ) * (X ^ 6 * dn 2 (PowerSeries.mk a))
      + C (-469328 : ℚ) * (X ^ 7 * dn 2 (PowerSeries.mk a))
      + C (65363 : ℚ) * (X ^ 1 * dn 1 (PowerSeries.mk a))
      + C (-727381 : ℚ) * (X ^ 2 * dn 1 (PowerSeries.mk a))
      + C (2923205 : ℚ) * (X ^ 3 * dn 1 (PowerSeries.mk a))
      + C (-5279279 : ℚ) * (X ^ 4 * dn 1 (PowerSeries.mk a))
      + C (4680658 : ℚ) * (X ^ 5 * dn 1 (PowerSeries.mk a))
      + C (-2061464 : ℚ) * (X ^ 6 * dn 1 (PowerSeries.mk a))
      + C (134638 : ℚ) * (X ^ 0 * dn 0 (PowerSeries.mk a))
      + C (-1178966 : ℚ) * (X ^ 1 * dn 0 (PowerSeries.mk a))
      + C (3196750 : ℚ) * (X ^ 2 * dn 0 (PowerSeries.mk a))
      + C (-2488288 : ℚ) * (X ^ 3 * dn 0 (PowerSeries.mk a))
      + C (-479776 : ℚ) * (X ^ 4 * dn 0 (PowerSeries.mk a))
      + C (913400 : ℚ) * (X ^ 5 * dn 0 (PowerSeries.mk a))
      - (C (200001 : ℚ) * X ^ 1 + C (-1642287 : ℚ) * X ^ 2 + C (4465368 : ℚ) * X ^ 3
        + C (-4015548 : ℚ) * X ^ 4 + C (2145732 : ℚ) * X ^ 5 + C (-1148064 : ℚ) * X ^ 6) = 0 := by
  have h := hT
  simp only [dn0, dn1, dn2, dn3]
  simp only [map_ofNat, map_neg, map_one]
  linear_combination h


lemma hrec (N : ℕ) :
    (-652 * ((N : ℚ) + 7) ^ 2 + 66015 * ((N : ℚ) + 7) + 134638) * a (N + 7)
      + (-652 * ((N : ℚ) + 7) ^ 2 - 725425 * ((N : ℚ) + 7) - 452889) * a (N + 6)
      + (72365 * ((N : ℚ) + 7) ^ 2 + 2561380 * ((N : ℚ) + 7) - 2215470) * a (N + 5)
      + (-410045 * ((N : ℚ) + 7) ^ 2 - 2408964 * ((N : ℚ) + 7) + 8429009) * a (N + 4)
      + (808312 * ((N : ℚ) + 7) ^ 2 - 2594150 * ((N : ℚ) + 7) - 3036168) * a (N + 3)
      + (-469328 * ((N : ℚ) + 7) ^ 2 + 3101144 * ((N : ℚ) + 7) - 2859120) * a (N + 2) = 0 := by
  have h := congrArg (coeff (N + 7)) hTC
  have e0_2 := coeff_term a 0 2 2 (N + 7) rfl (by omega)
  have e1_2 := coeff_term a 1 2 3 (N + 7) rfl (by omega)
  have e2_2 := coeff_term a 2 2 4 (N + 7) rfl (by omega)
  have e3_2 := coeff_term a 3 2 5 (N + 7) rfl (by omega)
  have e4_2 := coeff_term a 4 2 6 (N + 7) rfl (by omega)
  have e5_2 := coeff_term a 5 2 7 (N + 7) rfl (by omega)
  have e0_1 := coeff_term a 0 1 1 (N + 7) rfl (by omega)
  have e1_1 := coeff_term a 1 1 2 (N + 7) rfl (by omega)
  have e2_1 := coeff_term a 2 1 3 (N + 7) rfl (by omega)
  have e3_1 := coeff_term a 3 1 4 (N + 7) rfl (by omega)
  have e4_1 := coeff_term a 4 1 5 (N + 7) rfl (by omega)
  have e5_1 := coeff_term a 5 1 6 (N + 7) rfl (by omega)
  have e0_0 := coeff_term a 0 0 0 (N + 7) rfl (by omega)
  have e1_0 := coeff_term a 1 0 1 (N + 7) rfl (by omega)
  have e2_0 := coeff_term a 2 0 2 (N + 7) rfl (by omega)
  have e3_0 := coeff_term a 3 0 3 (N + 7) rfl (by omega)
  have e4_0 := coeff_term a 4 0 4 (N + 7) rfl (by omega)
  have e5_0 := coeff_term a 5 0 5 (N + 7) rfl (by omega)
  have s1 : coeff (N + 7) (X ^ 1 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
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
  simp only [LinearMap.map_add, LinearMap.map_sub, coeff_C_mul, e0_2, e1_2, e2_2, e3_2, e4_2, e5_2, e0_1, e1_1, e2_1, e3_1, e4_1, e5_1, e0_0, e1_0, e2_0, e3_0, e4_0, e5_0, s1, s2, s3, s4, s5, s6, LinearMap.map_zero,
    mul_zero, sub_zero, add_zero] at h
  simp only [t1, t2, t3, t4, t5, Nat.sub_zero, df1, df2, df3, Nat.descFactorial_zero, Nat.cast_one,
    mul_one] at h
  push_cast at h
  linear_combination h

end OMA.P228771

theorem OMA.solution : type_of% @OMA.S_oeis_a228771.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 7 := ⟨n - 7, by omega⟩
  have h := OMA.P228771.hrec N
  have t1 : N + 7 - 1 = N + 6 := by omega
  have t2 : N + 7 - 2 = N + 5 := by omega
  have t3 : N + 7 - 3 = N + 4 := by omega
  have t4 : N + 7 - 4 = N + 3 := by omega
  have t5 : N + 7 - 5 = N + 2 := by omega
  simp only [t1, t2, t3, t4, t5]
  push_cast
  linear_combination h
