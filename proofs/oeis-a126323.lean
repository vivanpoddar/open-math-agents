import OMAStatements.S_oeis_a126323
import Mathlib

namespace OMA.P126323

open PowerSeries OMA.S_oeis_a126323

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
noncomputable def F : PowerSeries ℚ := ((-2 + 27 * X - 136 * X ^ 2 + 318 * X ^ 3 - 342 * X ^ 4 + 135 * X ^ 5) + (2 - 21 * X + 77 * X ^ 2 - 111 * X ^ 3 + 45 * X ^ 4) * S) * (2 - 12 * X + 10 * X ^ 2 : PowerSeries ℚ)⁻¹

lemma hD0 : constantCoeff (2 - 12 * X + 10 * X ^ 2 : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hF : (2 - 12 * X + 10 * X ^ 2) * F = (-2 + 27 * X - 136 * X ^ 2 + 318 * X ^ 3 - 342 * X ^ 4 + 135 * X ^ 5) + (2 - 21 * X + 77 * X ^ 2 - 111 * X ^ 3 + 45 * X ^ 4) * S := by
  unfold F
  rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ hD0, mul_one]

lemma a_eq (j : ℕ) : a j = coeff (j + 2) F := by
  unfold a F
  congr 1
  try ring


lemma hconj : constantCoeff ((-2 + 27 * X - 136 * X ^ 2 + 318 * X ^ 3 - 342 * X ^ 4 + 135 * X ^ 5) - (2 - 21 * X + 77 * X ^ 2 - 111 * X ^ 3 + 45 * X ^ 4) * S : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hFX : F = X ^ 2 * ((-24 * X + 452 * X ^ 2 - 3504 * X ^ 3 + 14428 * X ^ 4 - 33816 * X ^ 5 + 44604 * X ^ 6 - 30240 * X ^ 7 + 8100 * X ^ 8) * ((-2 + 27 * X - 136 * X ^ 2 + 318 * X ^ 3 - 342 * X ^ 4 + 135 * X ^ 5) - (2 - 21 * X + 77 * X ^ 2 - 111 * X ^ 3 + 45 * X ^ 4) * S : PowerSeries ℚ)⁻¹ * (2 - 12 * X + 10 * X ^ 2 : PowerSeries ℚ)⁻¹) := by
  have h1 := PowerSeries.mul_inv_cancel _ hconj
  have h2 := hS
  unfold F
  unfold R at h2
  have key : ((-2 + 27 * X - 136 * X ^ 2 + 318 * X ^ 3 - 342 * X ^ 4 + 135 * X ^ 5) + (2 - 21 * X + 77 * X ^ 2 - 111 * X ^ 3 + 45 * X ^ 4) * S) = X ^ 2 * ((-24 * X + 452 * X ^ 2 - 3504 * X ^ 3 + 14428 * X ^ 4 - 33816 * X ^ 5 + 44604 * X ^ 6 - 30240 * X ^ 7 + 8100 * X ^ 8) * ((-2 + 27 * X - 136 * X ^ 2 + 318 * X ^ 3 - 342 * X ^ 4 + 135 * X ^ 5) - (2 - 21 * X + 77 * X ^ 2 - 111 * X ^ 3 + 45 * X ^ 4) * S : PowerSeries ℚ)⁻¹) := by
    linear_combination (-((-2 + 27 * X - 136 * X ^ 2 + 318 * X ^ 3 - 342 * X ^ 4 + 135 * X ^ 5) + (2 - 21 * X + 77 * X ^ 2 - 111 * X ^ 3 + 45 * X ^ 4) * S)) * h1
      + (-((2 - 21 * X + 77 * X ^ 2 - 111 * X ^ 3 + 45 * X ^ 4 : PowerSeries ℚ) ^ 2) * ((-2 + 27 * X - 136 * X ^ 2 + 318 * X ^ 3 - 342 * X ^ 4 + 135 * X ^ 5) - (2 - 21 * X + 77 * X ^ 2 - 111 * X ^ 3 + 45 * X ^ 4) * S : PowerSeries ℚ)⁻¹) * h2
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

lemma hG : X ^ 2 * (2 - 12 * X + 10 * X ^ 2) * G = (-2 + 27 * X - 136 * X ^ 2 + 318 * X ^ 3 - 342 * X ^ 4 + 135 * X ^ 5) + (2 - 21 * X + 77 * X ^ 2 - 111 * X ^ 3 + 45 * X ^ 4) * S := by
  have e : X ^ 2 * (2 - 12 * X + 10 * X ^ 2) * G = (2 - 12 * X + 10 * X ^ 2) * (X ^ 2 * G) := by ring
  rw [e, hGF]
  exact hF

lemma dP : derivative ℚ (-2 + 27 * X - 136 * X ^ 2 + 318 * X ^ 3 - 342 * X ^ 4 + 135 * X ^ 5 : PowerSeries ℚ) = 27 - 272 * X + 954 * X ^ 2 - 1368 * X ^ 3 + 675 * X ^ 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dQ : derivative ℚ (2 - 21 * X + 77 * X ^ 2 - 111 * X ^ 3 + 45 * X ^ 4 : PowerSeries ℚ) = -21 + 154 * X - 333 * X ^ 2 + 180 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dDl : derivative ℚ (1 - 6 * X + 5 * X ^ 2 : PowerSeries ℚ) = -6 + 10 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dD : derivative ℚ (X ^ 2 * (2 - 12 * X + 10 * X ^ 2) : PowerSeries ℚ) = 4 * X - 36 * X ^ 2 + 40 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring


lemma hE0 : (8 * X ^ 2 - 180 * X ^ 3 + 1684 * X ^ 4 - 8484 * X ^ 5 + 24916 * X ^ 6 - 43164 * X ^ 7 + 42620 * X ^ 8 - 21900 * X ^ 9 + 4500 * X ^ 10) * derivative ℚ G + (16 * X - 300 * X ^ 2 + 2180 * X ^ 3 - 7596 * X ^ 4 + 12148 * X ^ 5 - 4068 * X ^ 6 - 11380 * X ^ 7 + 13500 * X ^ 8 - 4500 * X ^ 9) * G = 72 * X ^ 2 - 1376 * X ^ 3 + 10872 * X ^ 4 - 45904 * X ^ 5 + 111288 * X ^ 6 - 153792 * X ^ 7 + 111240 * X ^ 8 - 32400 * X ^ 9 := by
  have h := ode S R (X ^ 2 * (2 - 12 * X + 10 * X ^ 2)) (-2 + 27 * X - 136 * X ^ 2 + 318 * X ^ 3 - 342 * X ^ 4 + 135 * X ^ 5) (2 - 21 * X + 77 * X ^ 2 - 111 * X ^ 3 + 45 * X ^ 4) G hS hG
  rw [dP, dQ, dD] at h
  unfold R at h
  rw [dDl] at h
  linear_combination h

lemma hE1 : (8 * X ^ 2 - 180 * X ^ 3 + 1684 * X ^ 4 - 8484 * X ^ 5 + 24916 * X ^ 6 - 43164 * X ^ 7 + 42620 * X ^ 8 - 21900 * X ^ 9 + 4500 * X ^ 10) * derivative ℚ (derivative ℚ G) + (32 * X - 840 * X ^ 2 + 8916 * X ^ 3 - 50016 * X ^ 4 + 161644 * X ^ 5 - 306216 * X ^ 6 + 329580 * X ^ 7 - 183600 * X ^ 8 + 40500 * X ^ 9) * derivative ℚ G + (16 - 600 * X + 6540 * X ^ 2 - 30384 * X ^ 3 + 60740 * X ^ 4 - 24408 * X ^ 5 - 79660 * X ^ 6 + 108000 * X ^ 7 - 40500 * X ^ 8) * G
    = 144 * X - 4128 * X ^ 2 + 43488 * X ^ 3 - 229520 * X ^ 4 + 667728 * X ^ 5 - 1076544 * X ^ 6 + 889920 * X ^ 7 - 291600 * X ^ 8 := by
  have h := congrArg (derivative ℚ) hE0
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero] at h
  push_cast at h
  linear_combination h

lemma hE2 : (8 * X ^ 2 - 180 * X ^ 3 + 1684 * X ^ 4 - 8484 * X ^ 5 + 24916 * X ^ 6 - 43164 * X ^ 7 + 42620 * X ^ 8 - 21900 * X ^ 9 + 4500 * X ^ 10) * derivative ℚ (derivative ℚ (derivative ℚ G)) + (48 * X - 1380 * X ^ 2 + 15652 * X ^ 3 - 92436 * X ^ 4 + 311140 * X ^ 5 - 608364 * X ^ 6 + 670540 * X ^ 7 - 380700 * X ^ 8 + 85500 * X ^ 9) * derivative ℚ (derivative ℚ G) + (48 - 2280 * X + 33288 * X ^ 2 - 230448 * X ^ 3 + 868960 * X ^ 4 - 1861704 * X ^ 5 + 2227400 * X ^ 6 - 1360800 * X ^ 7 + 324000 * X ^ 8) * derivative ℚ G + (-600 + 13080 * X - 91152 * X ^ 2 + 242960 * X ^ 3 - 122040 * X ^ 4 - 477960 * X ^ 5 + 756000 * X ^ 6 - 324000 * X ^ 7) * G
    = 144 - 8256 * X + 130464 * X ^ 2 - 918080 * X ^ 3 + 3338640 * X ^ 4 - 6459264 * X ^ 5 + 6229440 * X ^ 6 - 2332800 * X ^ 7 := by
  have h := congrArg (derivative ℚ) hE1
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero] at h
  push_cast at h
  linear_combination h


lemma hu : (8 - 180 * X + 1684 * X ^ 2 - 8484 * X ^ 3 + 24916 * X ^ 4 - 43164 * X ^ 5 + 42620 * X ^ 6 - 21900 * X ^ 7 + 4500 * X ^ 8 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma hT : (-1176 * X ^ 3 - 1176 * X ^ 4 + 43512 * X ^ 5 - 41160 * X ^ 6) * derivative ℚ (derivative ℚ (derivative ℚ G)) + (-356015 * X ^ 2 + 3324675 * X ^ 3 - 8711665 * X ^ 4 + 5648925 * X ^ 5) * derivative ℚ (derivative ℚ G) + (1041082 * X - 8704677 * X ^ 2 + 23574608 * X ^ 3 - 11200185 * X ^ 4) * derivative ℚ G + (4190030 - 19055823 * X - 2667596 * X ^ 2 + 11200185 * X ^ 3) * G - (15693336 * X - 72161172 * X ^ 2 + 80641332 * X ^ 3) = 0 := by
  have hc : (X ^ 2 * (8 - 180 * X + 1684 * X ^ 2 - 8484 * X ^ 3 + 24916 * X ^ 4 - 43164 * X ^ 5 + 42620 * X ^ 6 - 21900 * X ^ 7 + 4500 * X ^ 8) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu
  have hm : (X ^ 2 * (8 - 180 * X + 1684 * X ^ 2 - 8484 * X ^ 3 + 24916 * X ^ 4 - 43164 * X ^ 5 + 42620 * X ^ 6 - 21900 * X ^ 7 + 4500 * X ^ 8)) ^ 3 * ((-1176 * X ^ 3 - 1176 * X ^ 4 + 43512 * X ^ 5 - 41160 * X ^ 6) * derivative ℚ (derivative ℚ (derivative ℚ G)) + (-356015 * X ^ 2 + 3324675 * X ^ 3 - 8711665 * X ^ 4 + 5648925 * X ^ 5) * derivative ℚ (derivative ℚ G) + (1041082 * X - 8704677 * X ^ 2 + 23574608 * X ^ 3 - 11200185 * X ^ 4) * derivative ℚ G + (4190030 - 19055823 * X - 2667596 * X ^ 2 + 11200185 * X ^ 3) * G - (15693336 * X - 72161172 * X ^ 2 + 80641332 * X ^ 3)) = 0 := by
    linear_combination (156414336 * X ^ 5 - 8783216640 * X ^ 6 + 229043787488 * X ^ 7 - 3682974477408 * X ^ 8 + 40891063293056 * X ^ 9 - 332643317973504 * X ^ 10 + 2053254010291456 * X ^ 11 - 9826336243817088 * X ^ 12 + 36942797067060608 * X ^ 13 - 109895218649879040 * X ^ 14 + 259323201254157760 * X ^ 15 - 484687190070308928 * X ^ 16 + 713609687970406784 * X ^ 17 - 819492766372462080 * X ^ 18 + 722763202104435200 * X ^ 19 - 478208045751312000 * X ^ 20 + 228868682796000000 * X ^ 21 - 74591185694400000 * X ^ 22 + 14773968229500000 * X ^ 23 - 1338835837500000 * X ^ 24) * hE0 + (-22333376 * X ^ 6 + 1215410304 * X ^ 7 - 30765386160 * X ^ 8 + 480919937808 * X ^ 9 - 5198312308160 * X ^ 10 + 41226551570880 * X ^ 11 - 248418714140032 * X ^ 12 + 1162065058157568 * X ^ 13 - 4275566263721792 * X ^ 14 + 12461464085428416 * X ^ 15 - 28842469702066528 * X ^ 16 + 52929851648570784 * X ^ 17 - 76589361425324352 * X ^ 18 + 86519957341765440 * X ^ 19 - 75128027072012800 * X ^ 20 + 48978830739792000 * X ^ 21 - 23115201330240000 * X ^ 22 + 7434307877400000 * X ^ 23 - 1454138871750000 * X ^ 24 + 130227041250000 * X ^ 25) * hE1 + (-75264 * X ^ 7 + 3311616 * X ^ 8 - 63616896 * X ^ 9 + 674835840 * X ^ 10 - 3822282240 * X ^ 11 + 2840388096 * X ^ 12 + 146731232256 * X ^ 13 - 1438311899136 * X ^ 14 + 7979914145280 * X ^ 15 - 30789482196480 * X ^ 16 + 87829274335488 * X ^ 17 - 189716294353152 * X ^ 18 + 312787984707072 * X ^ 19 - 392895232289280 * X ^ 20 + 372196940236800 * X ^ 21 - 260724938880000 * X ^ 22 + 130592448000000 * X ^ 23 - 44128929600000 * X ^ 24 + 8993754000000 * X ^ 25 - 833490000000 * X ^ 26) * hE2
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


lemma hTC : C (-1176 : ℚ) * (X ^ 3 * dn 3 (PowerSeries.mk a))
      + C (-1176 : ℚ) * (X ^ 4 * dn 3 (PowerSeries.mk a))
      + C (43512 : ℚ) * (X ^ 5 * dn 3 (PowerSeries.mk a))
      + C (-41160 : ℚ) * (X ^ 6 * dn 3 (PowerSeries.mk a))
      + C (-356015 : ℚ) * (X ^ 2 * dn 2 (PowerSeries.mk a))
      + C (3324675 : ℚ) * (X ^ 3 * dn 2 (PowerSeries.mk a))
      + C (-8711665 : ℚ) * (X ^ 4 * dn 2 (PowerSeries.mk a))
      + C (5648925 : ℚ) * (X ^ 5 * dn 2 (PowerSeries.mk a))
      + C (1041082 : ℚ) * (X ^ 1 * dn 1 (PowerSeries.mk a))
      + C (-8704677 : ℚ) * (X ^ 2 * dn 1 (PowerSeries.mk a))
      + C (23574608 : ℚ) * (X ^ 3 * dn 1 (PowerSeries.mk a))
      + C (-11200185 : ℚ) * (X ^ 4 * dn 1 (PowerSeries.mk a))
      + C (4190030 : ℚ) * (X ^ 0 * dn 0 (PowerSeries.mk a))
      + C (-19055823 : ℚ) * (X ^ 1 * dn 0 (PowerSeries.mk a))
      + C (-2667596 : ℚ) * (X ^ 2 * dn 0 (PowerSeries.mk a))
      + C (11200185 : ℚ) * (X ^ 3 * dn 0 (PowerSeries.mk a))
      - (C (15693336 : ℚ) * X ^ 1 + C (-72161172 : ℚ) * X ^ 2 + C (80641332 : ℚ) * X ^ 3) = 0 := by
  have h := hT
  simp only [dn0, dn1, dn2, dn3]
  simp only [map_ofNat, map_neg, map_one]
  linear_combination h


lemma hrec (N : ℕ) :
    (-1176 * ((N : ℚ) + 4) ^ 3 - 352487 * ((N : ℚ) + 4) ^ 2 + 1394745 * ((N : ℚ) + 4) + 4190030) * a (N + 4)
      + (-1176 * ((N : ℚ) + 4) ^ 3 + 3331731 * ((N : ℚ) + 4) ^ 2 - 18691638 * ((N : ℚ) + 4) - 3694740) * a (N + 3)
      + (43512 * ((N : ℚ) + 4) ^ 3 - 9103273 * ((N : ℚ) + 4) ^ 2 + 68264245 * ((N : ℚ) + 4) - 103131090) * a (N + 2)
      + (-41160 * ((N : ℚ) + 4) ^ 3 + 6142845 * ((N : ℚ) + 4) ^ 2 - 52677180 * ((N : ℚ) + 4) + 115057440) * a (N + 1) = 0 := by
  have h := congrArg (coeff (N + 4)) hTC
  have e0_3 := coeff_term a 0 3 3 (N + 4) rfl (by omega)
  have e1_3 := coeff_term a 1 3 4 (N + 4) rfl (by omega)
  have e2_3 := coeff_term a 2 3 5 (N + 4) rfl (by omega)
  have e3_3 := coeff_term a 3 3 6 (N + 4) rfl (by omega)
  have e0_2 := coeff_term a 0 2 2 (N + 4) rfl (by omega)
  have e1_2 := coeff_term a 1 2 3 (N + 4) rfl (by omega)
  have e2_2 := coeff_term a 2 2 4 (N + 4) rfl (by omega)
  have e3_2 := coeff_term a 3 2 5 (N + 4) rfl (by omega)
  have e0_1 := coeff_term a 0 1 1 (N + 4) rfl (by omega)
  have e1_1 := coeff_term a 1 1 2 (N + 4) rfl (by omega)
  have e2_1 := coeff_term a 2 1 3 (N + 4) rfl (by omega)
  have e3_1 := coeff_term a 3 1 4 (N + 4) rfl (by omega)
  have e0_0 := coeff_term a 0 0 0 (N + 4) rfl (by omega)
  have e1_0 := coeff_term a 1 0 1 (N + 4) rfl (by omega)
  have e2_0 := coeff_term a 2 0 2 (N + 4) rfl (by omega)
  have e3_0 := coeff_term a 3 0 3 (N + 4) rfl (by omega)
  have s1 : coeff (N + 4) (X ^ 1 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s2 : coeff (N + 4) (X ^ 2 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s3 : coeff (N + 4) (X ^ 3 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have t1 : N + 4 - 1 = N + 3 := by omega
  have t2 : N + 4 - 2 = N + 2 := by omega
  have t3 : N + 4 - 3 = N + 1 := by omega
  simp only [LinearMap.map_add, LinearMap.map_sub, coeff_C_mul, e0_3, e1_3, e2_3, e3_3, e0_2, e1_2, e2_2, e3_2, e0_1, e1_1, e2_1, e3_1, e0_0, e1_0, e2_0, e3_0, s1, s2, s3, LinearMap.map_zero,
    mul_zero, sub_zero, add_zero] at h
  simp only [t1, t2, t3, Nat.sub_zero, df1, df2, df3, Nat.descFactorial_zero, Nat.cast_one,
    mul_one] at h
  push_cast at h
  linear_combination h

end OMA.P126323

theorem OMA.solution : type_of% @OMA.S_oeis_a126323.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 4 := ⟨n - 4, by omega⟩
  have h := OMA.P126323.hrec N
  have t1 : N + 4 - 1 = N + 3 := by omega
  have t2 : N + 4 - 2 = N + 2 := by omega
  have t3 : N + 4 - 3 = N + 1 := by omega
  simp only [t1, t2, t3]
  push_cast
  linear_combination h
