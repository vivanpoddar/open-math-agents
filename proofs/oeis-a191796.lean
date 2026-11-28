import OMAStatements.S_oeis_a191796
import Mathlib

namespace OMA.P191796

open PowerSeries OMA.S_oeis_a191796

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
noncomputable def F : PowerSeries ℚ := ((1 - 7 * X ^ 2 - X ^ 3 + 12 * X ^ 4 + 4 * X ^ 5) + (-1 + 5 * X ^ 2 + X ^ 3 - 4 * X ^ 4) * S) * (2 - 4 * X - 8 * X ^ 2 + 16 * X ^ 3 : PowerSeries ℚ)⁻¹

lemma hD0 : constantCoeff (2 - 4 * X - 8 * X ^ 2 + 16 * X ^ 3 : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hF : (2 - 4 * X - 8 * X ^ 2 + 16 * X ^ 3) * F = (1 - 7 * X ^ 2 - X ^ 3 + 12 * X ^ 4 + 4 * X ^ 5) + (-1 + 5 * X ^ 2 + X ^ 3 - 4 * X ^ 4) * S := by
  unfold F
  rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ hD0, mul_one]

lemma a_eq (j : ℕ) : a j = coeff (j + 1) F := by
  unfold a F
  congr 1
  try ring


lemma hconj : constantCoeff ((1 - 7 * X ^ 2 - X ^ 3 + 12 * X ^ 4 + 4 * X ^ 5) - (-1 + 5 * X ^ 2 + X ^ 3 - 4 * X ^ 4) * S : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hFX : F = X ^ 1 * ((4 * X ^ 4 + 4 * X ^ 5 - 32 * X ^ 6 - 36 * X ^ 7 + 64 * X ^ 8 + 80 * X ^ 9) * ((1 - 7 * X ^ 2 - X ^ 3 + 12 * X ^ 4 + 4 * X ^ 5) - (-1 + 5 * X ^ 2 + X ^ 3 - 4 * X ^ 4) * S : PowerSeries ℚ)⁻¹ * (2 - 4 * X - 8 * X ^ 2 + 16 * X ^ 3 : PowerSeries ℚ)⁻¹) := by
  have h1 := PowerSeries.mul_inv_cancel _ hconj
  have h2 := hS
  unfold F
  unfold R at h2
  have key : ((1 - 7 * X ^ 2 - X ^ 3 + 12 * X ^ 4 + 4 * X ^ 5) + (-1 + 5 * X ^ 2 + X ^ 3 - 4 * X ^ 4) * S) = X ^ 1 * ((4 * X ^ 4 + 4 * X ^ 5 - 32 * X ^ 6 - 36 * X ^ 7 + 64 * X ^ 8 + 80 * X ^ 9) * ((1 - 7 * X ^ 2 - X ^ 3 + 12 * X ^ 4 + 4 * X ^ 5) - (-1 + 5 * X ^ 2 + X ^ 3 - 4 * X ^ 4) * S : PowerSeries ℚ)⁻¹) := by
    linear_combination (-((1 - 7 * X ^ 2 - X ^ 3 + 12 * X ^ 4 + 4 * X ^ 5) + (-1 + 5 * X ^ 2 + X ^ 3 - 4 * X ^ 4) * S)) * h1
      + (-((-1 + 5 * X ^ 2 + X ^ 3 - 4 * X ^ 4 : PowerSeries ℚ) ^ 2) * ((1 - 7 * X ^ 2 - X ^ 3 + 12 * X ^ 4 + 4 * X ^ 5) - (-1 + 5 * X ^ 2 + X ^ 3 - 4 * X ^ 4) * S : PowerSeries ℚ)⁻¹) * h2
  rw [key]
  ring

lemma hGF : X ^ 1 * G = F := by
  ext j
  rw [hFX, coeff_X_pow_mul', coeff_X_pow_mul']
  by_cases hj : 1 ≤ j
  · rw [if_pos hj, if_pos hj, G, coeff_mk, a_eq, hFX]
    have e : j - 1 + 1 = j := by omega
    rw [e, coeff_X_pow_mul', if_pos hj]
  · rw [if_neg hj, if_neg hj]

lemma hG : X ^ 1 * (2 - 4 * X - 8 * X ^ 2 + 16 * X ^ 3) * G = (1 - 7 * X ^ 2 - X ^ 3 + 12 * X ^ 4 + 4 * X ^ 5) + (-1 + 5 * X ^ 2 + X ^ 3 - 4 * X ^ 4) * S := by
  have e : X ^ 1 * (2 - 4 * X - 8 * X ^ 2 + 16 * X ^ 3) * G = (2 - 4 * X - 8 * X ^ 2 + 16 * X ^ 3) * (X ^ 1 * G) := by ring
  rw [e, hGF]
  exact hF

lemma dP : derivative ℚ (1 - 7 * X ^ 2 - X ^ 3 + 12 * X ^ 4 + 4 * X ^ 5 : PowerSeries ℚ) = -14 * X - 3 * X ^ 2 + 48 * X ^ 3 + 20 * X ^ 4 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dQ : derivative ℚ (-1 + 5 * X ^ 2 + X ^ 3 - 4 * X ^ 4 : PowerSeries ℚ) = 10 * X + 3 * X ^ 2 - 16 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dDl : derivative ℚ (1 - 4 * X ^ 2 : PowerSeries ℚ) = -8 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dD : derivative ℚ (X ^ 1 * (2 - 4 * X - 8 * X ^ 2 + 16 * X ^ 3) : PowerSeries ℚ) = 2 - 8 * X - 24 * X ^ 2 + 64 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring


lemma hE0 : (-4 * X + 8 * X ^ 2 + 52 * X ^ 3 - 100 * X ^ 4 - 248 * X ^ 5 + 448 * X ^ 6 + 512 * X ^ 7 - 832 * X ^ 8 - 384 * X ^ 9 + 512 * X ^ 10) * derivative ℚ G + (-4 + 16 * X + 28 * X ^ 2 - 168 * X ^ 3 + 8 * X ^ 4 + 528 * X ^ 5 - 352 * X ^ 6 - 320 * X ^ 7 + 512 * X ^ 8 - 512 * X ^ 9) * G = -20 * X ^ 4 - 24 * X ^ 5 + 152 * X ^ 6 + 200 * X ^ 7 - 288 * X ^ 8 - 416 * X ^ 9 := by
  have h := ode S R (X ^ 1 * (2 - 4 * X - 8 * X ^ 2 + 16 * X ^ 3)) (1 - 7 * X ^ 2 - X ^ 3 + 12 * X ^ 4 + 4 * X ^ 5) (-1 + 5 * X ^ 2 + X ^ 3 - 4 * X ^ 4) G hS hG
  rw [dP, dQ, dD] at h
  unfold R at h
  rw [dDl] at h
  linear_combination h

lemma hE1 : (-4 * X + 8 * X ^ 2 + 52 * X ^ 3 - 100 * X ^ 4 - 248 * X ^ 5 + 448 * X ^ 6 + 512 * X ^ 7 - 832 * X ^ 8 - 384 * X ^ 9 + 512 * X ^ 10) * derivative ℚ (derivative ℚ G) + (-8 + 32 * X + 184 * X ^ 2 - 568 * X ^ 3 - 1232 * X ^ 4 + 3216 * X ^ 5 + 3232 * X ^ 6 - 6976 * X ^ 7 - 2944 * X ^ 8 + 4608 * X ^ 9) * derivative ℚ G + (16 + 56 * X - 504 * X ^ 2 + 32 * X ^ 3 + 2640 * X ^ 4 - 2112 * X ^ 5 - 2240 * X ^ 6 + 4096 * X ^ 7 - 4608 * X ^ 8) * G
    = -80 * X ^ 3 - 120 * X ^ 4 + 912 * X ^ 5 + 1400 * X ^ 6 - 2304 * X ^ 7 - 3744 * X ^ 8 := by
  have h := congrArg (derivative ℚ) hE0
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero] at h
  push_cast at h
  linear_combination h

lemma hE2 : (-4 * X + 8 * X ^ 2 + 52 * X ^ 3 - 100 * X ^ 4 - 248 * X ^ 5 + 448 * X ^ 6 + 512 * X ^ 7 - 832 * X ^ 8 - 384 * X ^ 9 + 512 * X ^ 10) * derivative ℚ (derivative ℚ (derivative ℚ G)) + (-12 + 48 * X + 340 * X ^ 2 - 968 * X ^ 3 - 2472 * X ^ 4 + 5904 * X ^ 5 + 6816 * X ^ 6 - 13632 * X ^ 7 - 6400 * X ^ 8 + 9728 * X ^ 9) * derivative ℚ (derivative ℚ G) + (48 + 424 * X - 2208 * X ^ 2 - 4896 * X ^ 3 + 18720 * X ^ 4 + 17280 * X ^ 5 - 51072 * X ^ 6 - 19456 * X ^ 7 + 36864 * X ^ 8) * derivative ℚ G + (56 - 1008 * X + 96 * X ^ 2 + 10560 * X ^ 3 - 10560 * X ^ 4 - 13440 * X ^ 5 + 28672 * X ^ 6 - 36864 * X ^ 7) * G
    = -240 * X ^ 2 - 480 * X ^ 3 + 4560 * X ^ 4 + 8400 * X ^ 5 - 16128 * X ^ 6 - 29952 * X ^ 7 := by
  have h := congrArg (derivative ℚ) hE1
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero] at h
  push_cast at h
  linear_combination h


lemma hu : (-4 + 8 * X + 52 * X ^ 2 - 100 * X ^ 3 - 248 * X ^ 4 + 448 * X ^ 5 + 512 * X ^ 6 - 832 * X ^ 7 - 384 * X ^ 8 + 512 * X ^ 9 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma hT : (-2527 * X ^ 3 - 2527 * X ^ 4 + 25270 * X ^ 5 + 10108 * X ^ 6 - 60648 * X ^ 7) * derivative ℚ (derivative ℚ (derivative ℚ G)) + (-26071 * X ^ 2 + 52838 * X ^ 3 + 229242 * X ^ 4 - 160812 * X ^ 5 - 600912 * X ^ 6) * derivative ℚ (derivative ℚ G) + (109580 * X - 44742 * X ^ 2 - 369600 * X ^ 3 - 333792 * X ^ 4 - 260160 * X ^ 5) * derivative ℚ G + (146560 - 458700 * X - 15204 * X ^ 2 + 268752 * X ^ 3 + 260160 * X ^ 4) * G - (211380 * X ^ 4) = 0 := by
  have hc : (X ^ 1 * (-4 + 8 * X + 52 * X ^ 2 - 100 * X ^ 3 - 248 * X ^ 4 + 448 * X ^ 5 + 512 * X ^ 6 - 832 * X ^ 7 - 384 * X ^ 8 + 512 * X ^ 9) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu
  have hm : (X ^ 1 * (-4 + 8 * X + 52 * X ^ 2 - 100 * X ^ 3 - 248 * X ^ 4 + 448 * X ^ 5 + 512 * X ^ 6 - 832 * X ^ 7 - 384 * X ^ 8 + 512 * X ^ 9)) ^ 3 * ((-2527 * X ^ 3 - 2527 * X ^ 4 + 25270 * X ^ 5 + 10108 * X ^ 6 - 60648 * X ^ 7) * derivative ℚ (derivative ℚ (derivative ℚ G)) + (-26071 * X ^ 2 + 52838 * X ^ 3 + 229242 * X ^ 4 - 160812 * X ^ 5 - 600912 * X ^ 6) * derivative ℚ (derivative ℚ G) + (109580 * X - 44742 * X ^ 2 - 369600 * X ^ 3 - 333792 * X ^ 4 - 260160 * X ^ 5) * derivative ℚ G + (146560 - 458700 * X - 15204 * X ^ 2 + 268752 * X ^ 3 + 260160 * X ^ 4) * G - (211380 * X ^ 4)) = 0 := by
    linear_combination (2344960 * X ^ 3 - 13212480 * X ^ 4 - 53035104 * X ^ 5 + 413512640 * X ^ 6 + 342729344 * X ^ 7 - 5614063008 * X ^ 8 + 1540190496 * X ^ 9 + 43071210272 * X ^ 10 - 37895556096 * X ^ 11 - 203062723584 * X ^ 12 + 269256305408 * X ^ 13 + 593320995840 * X ^ 14 - 1055544962048 * X ^ 15 - 995926853632 * X ^ 16 + 2496824008704 * X ^ 17 + 640190095360 * X ^ 18 - 3492555882496 * X ^ 19 + 689980243968 * X ^ 20 + 2532247011328 * X ^ 21 - 1480423112704 * X ^ 22 - 519099383808 * X ^ 23 + 750289158144 * X ^ 24 - 224422526976 * X ^ 25) * hE0 + (-295840 * X ^ 4 + 1907472 * X ^ 5 + 3479296 * X ^ 6 - 49644176 * X ^ 7 + 43446544 * X ^ 8 + 518156672 * X ^ 9 - 1186292512 * X ^ 10 - 2502360896 * X ^ 11 + 10943007936 * X ^ 12 + 2261257088 * X ^ 13 - 55552999424 * X ^ 14 + 38449044480 * X ^ 15 + 168907832320 * X ^ 16 - 227244099584 * X ^ 17 - 298204037120 * X ^ 18 + 628158054400 * X ^ 19 + 241339482112 * X ^ 20 - 972699828224 * X ^ 21 + 67813507072 * X ^ 22 + 809424388096 * X ^ 23 - 273420124160 * X ^ 24 - 281498091520 * X ^ 25 + 144546201600 * X ^ 26) * hE1 + (-40432 * X ^ 5 + 121296 * X ^ 6 + 1455552 * X ^ 7 - 4690112 * X ^ 8 - 22439760 * X ^ 9 + 79125424 * X ^ 10 + 193386256 * X ^ 11 - 769865712 * X ^ 12 - 1008454944 * X ^ 13 + 4793294464 * X ^ 14 + 3129760256 * X ^ 15 - 19968232704 * X ^ 16 - 4638359040 * X ^ 17 + 56348622848 * X ^ 18 - 3053424640 * X ^ 19 - 106228125696 * X ^ 20 + 27304861696 * X ^ 21 + 127767707648 * X ^ 22 - 51670155264 * X ^ 23 - 88269848576 * X ^ 24 + 45376995328 * X ^ 25 + 26497515520 * X ^ 26 - 15898509312 * X ^ 27) * hE2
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


lemma hTC : C (-2527 : ℚ) * (X ^ 3 * dn 3 (PowerSeries.mk a))
      + C (-2527 : ℚ) * (X ^ 4 * dn 3 (PowerSeries.mk a))
      + C (25270 : ℚ) * (X ^ 5 * dn 3 (PowerSeries.mk a))
      + C (10108 : ℚ) * (X ^ 6 * dn 3 (PowerSeries.mk a))
      + C (-60648 : ℚ) * (X ^ 7 * dn 3 (PowerSeries.mk a))
      + C (-26071 : ℚ) * (X ^ 2 * dn 2 (PowerSeries.mk a))
      + C (52838 : ℚ) * (X ^ 3 * dn 2 (PowerSeries.mk a))
      + C (229242 : ℚ) * (X ^ 4 * dn 2 (PowerSeries.mk a))
      + C (-160812 : ℚ) * (X ^ 5 * dn 2 (PowerSeries.mk a))
      + C (-600912 : ℚ) * (X ^ 6 * dn 2 (PowerSeries.mk a))
      + C (109580 : ℚ) * (X ^ 1 * dn 1 (PowerSeries.mk a))
      + C (-44742 : ℚ) * (X ^ 2 * dn 1 (PowerSeries.mk a))
      + C (-369600 : ℚ) * (X ^ 3 * dn 1 (PowerSeries.mk a))
      + C (-333792 : ℚ) * (X ^ 4 * dn 1 (PowerSeries.mk a))
      + C (-260160 : ℚ) * (X ^ 5 * dn 1 (PowerSeries.mk a))
      + C (146560 : ℚ) * (X ^ 0 * dn 0 (PowerSeries.mk a))
      + C (-458700 : ℚ) * (X ^ 1 * dn 0 (PowerSeries.mk a))
      + C (-15204 : ℚ) * (X ^ 2 * dn 0 (PowerSeries.mk a))
      + C (268752 : ℚ) * (X ^ 3 * dn 0 (PowerSeries.mk a))
      + C (260160 : ℚ) * (X ^ 4 * dn 0 (PowerSeries.mk a))
      - (C (211380 : ℚ) * X ^ 4) = 0 := by
  have h := hT
  simp only [dn0, dn1, dn2, dn3]
  simp only [map_ofNat, map_neg, map_one]
  linear_combination h


lemma hrec (N : ℕ) :
    (-2527 * ((N : ℚ) + 5) ^ 3 - 18490 * ((N : ℚ) + 5) ^ 2 + 130597 * ((N : ℚ) + 5) + 146560) * a (N + 5)
      + (-2527 * ((N : ℚ) + 5) ^ 3 + 68000 * ((N : ℚ) + 5) ^ 2 - 231053 * ((N : ℚ) + 5) - 293120) * a (N + 4)
      + (25270 * ((N : ℚ) + 5) ^ 3 + 1812 * ((N : ℚ) + 5) ^ 2 - 858790 * ((N : ℚ) + 5) + 1492968) * a (N + 3)
      + (10108 * ((N : ℚ) + 5) ^ 3 - 282108 * ((N : ℚ) + 5) ^ 2 + 1266968 * ((N : ℚ) + 5) - 1266096) * a (N + 2)
      + (-60648 * ((N : ℚ) + 5) ^ 3 + 308808 * ((N : ℚ) + 5) ^ 2 + 660096 * ((N : ℚ) + 5) - 3439680) * a (N + 1) = 0 := by
  have h := congrArg (coeff (N + 5)) hTC
  have e0_3 := coeff_term a 0 3 3 (N + 5) rfl (by omega)
  have e1_3 := coeff_term a 1 3 4 (N + 5) rfl (by omega)
  have e2_3 := coeff_term a 2 3 5 (N + 5) rfl (by omega)
  have e3_3 := coeff_term a 3 3 6 (N + 5) rfl (by omega)
  have e4_3 := coeff_term a 4 3 7 (N + 5) rfl (by omega)
  have e0_2 := coeff_term a 0 2 2 (N + 5) rfl (by omega)
  have e1_2 := coeff_term a 1 2 3 (N + 5) rfl (by omega)
  have e2_2 := coeff_term a 2 2 4 (N + 5) rfl (by omega)
  have e3_2 := coeff_term a 3 2 5 (N + 5) rfl (by omega)
  have e4_2 := coeff_term a 4 2 6 (N + 5) rfl (by omega)
  have e0_1 := coeff_term a 0 1 1 (N + 5) rfl (by omega)
  have e1_1 := coeff_term a 1 1 2 (N + 5) rfl (by omega)
  have e2_1 := coeff_term a 2 1 3 (N + 5) rfl (by omega)
  have e3_1 := coeff_term a 3 1 4 (N + 5) rfl (by omega)
  have e4_1 := coeff_term a 4 1 5 (N + 5) rfl (by omega)
  have e0_0 := coeff_term a 0 0 0 (N + 5) rfl (by omega)
  have e1_0 := coeff_term a 1 0 1 (N + 5) rfl (by omega)
  have e2_0 := coeff_term a 2 0 2 (N + 5) rfl (by omega)
  have e3_0 := coeff_term a 3 0 3 (N + 5) rfl (by omega)
  have e4_0 := coeff_term a 4 0 4 (N + 5) rfl (by omega)
  have s4 : coeff (N + 5) (X ^ 4 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have t1 : N + 5 - 1 = N + 4 := by omega
  have t2 : N + 5 - 2 = N + 3 := by omega
  have t3 : N + 5 - 3 = N + 2 := by omega
  have t4 : N + 5 - 4 = N + 1 := by omega
  simp only [LinearMap.map_add, LinearMap.map_sub, coeff_C_mul, e0_3, e1_3, e2_3, e3_3, e4_3, e0_2, e1_2, e2_2, e3_2, e4_2, e0_1, e1_1, e2_1, e3_1, e4_1, e0_0, e1_0, e2_0, e3_0, e4_0, s4, LinearMap.map_zero,
    mul_zero, sub_zero, add_zero] at h
  simp only [t1, t2, t3, t4, Nat.sub_zero, df1, df2, df3, Nat.descFactorial_zero, Nat.cast_one,
    mul_one] at h
  push_cast at h
  linear_combination h

end OMA.P191796

theorem OMA.solution : type_of% @OMA.S_oeis_a191796.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 5 := ⟨n - 5, by omega⟩
  have h := OMA.P191796.hrec N
  have t1 : N + 5 - 1 = N + 4 := by omega
  have t2 : N + 5 - 2 = N + 3 := by omega
  have t3 : N + 5 - 3 = N + 2 := by omega
  have t4 : N + 5 - 4 = N + 1 := by omega
  simp only [t1, t2, t3, t4]
  push_cast
  linear_combination h
