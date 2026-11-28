import OMAStatements.S_oeis_a166290
import Mathlib

namespace OMA.P166290

open PowerSeries OMA.S_oeis_a166290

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
noncomputable def F : PowerSeries ℚ := ((-2 + 5 * X + X ^ 2 + X ^ 3 - 5 * X ^ 4 - X ^ 5 + X ^ 6) + (2 - 3 * X - 2 * X ^ 2 - 2 * X ^ 3 + X ^ 4) * S) * (2 - 4 * X - 2 * X ^ 2 - 4 * X ^ 3 + 2 * X ^ 4 : PowerSeries ℚ)⁻¹

lemma hD0 : constantCoeff (2 - 4 * X - 2 * X ^ 2 - 4 * X ^ 3 + 2 * X ^ 4 : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hF : (2 - 4 * X - 2 * X ^ 2 - 4 * X ^ 3 + 2 * X ^ 4) * F = (-2 + 5 * X + X ^ 2 + X ^ 3 - 5 * X ^ 4 - X ^ 5 + X ^ 6) + (2 - 3 * X - 2 * X ^ 2 - 2 * X ^ 3 + X ^ 4) * S := by
  unfold F
  rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ hD0, mul_one]

lemma a_eq (j : ℕ) : a j = coeff (j + 2) F := by
  unfold a F
  congr 1
  try ring


lemma hconj : constantCoeff ((-2 + 5 * X + X ^ 2 + X ^ 3 - 5 * X ^ 4 - X ^ 5 + X ^ 6) - (2 - 3 * X - 2 * X ^ 2 - 2 * X ^ 3 + X ^ 4) * S : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hFX : F = X ^ 2 * ((-8 * X ^ 2 + 12 * X ^ 3 + 8 * X ^ 4 + 40 * X ^ 5 + 8 * X ^ 7 - 16 * X ^ 8 + 4 * X ^ 9) * ((-2 + 5 * X + X ^ 2 + X ^ 3 - 5 * X ^ 4 - X ^ 5 + X ^ 6) - (2 - 3 * X - 2 * X ^ 2 - 2 * X ^ 3 + X ^ 4) * S : PowerSeries ℚ)⁻¹ * (2 - 4 * X - 2 * X ^ 2 - 4 * X ^ 3 + 2 * X ^ 4 : PowerSeries ℚ)⁻¹) := by
  have h1 := PowerSeries.mul_inv_cancel _ hconj
  have h2 := hS
  unfold F
  unfold R at h2
  have key : ((-2 + 5 * X + X ^ 2 + X ^ 3 - 5 * X ^ 4 - X ^ 5 + X ^ 6) + (2 - 3 * X - 2 * X ^ 2 - 2 * X ^ 3 + X ^ 4) * S) = X ^ 2 * ((-8 * X ^ 2 + 12 * X ^ 3 + 8 * X ^ 4 + 40 * X ^ 5 + 8 * X ^ 7 - 16 * X ^ 8 + 4 * X ^ 9) * ((-2 + 5 * X + X ^ 2 + X ^ 3 - 5 * X ^ 4 - X ^ 5 + X ^ 6) - (2 - 3 * X - 2 * X ^ 2 - 2 * X ^ 3 + X ^ 4) * S : PowerSeries ℚ)⁻¹) := by
    linear_combination (-((-2 + 5 * X + X ^ 2 + X ^ 3 - 5 * X ^ 4 - X ^ 5 + X ^ 6) + (2 - 3 * X - 2 * X ^ 2 - 2 * X ^ 3 + X ^ 4) * S)) * h1
      + (-((2 - 3 * X - 2 * X ^ 2 - 2 * X ^ 3 + X ^ 4 : PowerSeries ℚ) ^ 2) * ((-2 + 5 * X + X ^ 2 + X ^ 3 - 5 * X ^ 4 - X ^ 5 + X ^ 6) - (2 - 3 * X - 2 * X ^ 2 - 2 * X ^ 3 + X ^ 4) * S : PowerSeries ℚ)⁻¹) * h2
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

lemma hG : X ^ 2 * (2 - 4 * X - 2 * X ^ 2 - 4 * X ^ 3 + 2 * X ^ 4) * G = (-2 + 5 * X + X ^ 2 + X ^ 3 - 5 * X ^ 4 - X ^ 5 + X ^ 6) + (2 - 3 * X - 2 * X ^ 2 - 2 * X ^ 3 + X ^ 4) * S := by
  have e : X ^ 2 * (2 - 4 * X - 2 * X ^ 2 - 4 * X ^ 3 + 2 * X ^ 4) * G = (2 - 4 * X - 2 * X ^ 2 - 4 * X ^ 3 + 2 * X ^ 4) * (X ^ 2 * G) := by ring
  rw [e, hGF]
  exact hF

lemma dP : derivative ℚ (-2 + 5 * X + X ^ 2 + X ^ 3 - 5 * X ^ 4 - X ^ 5 + X ^ 6 : PowerSeries ℚ) = 5 + 2 * X + 3 * X ^ 2 - 20 * X ^ 3 - 5 * X ^ 4 + 6 * X ^ 5 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dQ : derivative ℚ (2 - 3 * X - 2 * X ^ 2 - 2 * X ^ 3 + X ^ 4 : PowerSeries ℚ) = -3 - 4 * X - 6 * X ^ 2 + 4 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dDl : derivative ℚ (1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4 : PowerSeries ℚ) = -2 - 2 * X - 6 * X ^ 2 + 4 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dD : derivative ℚ (X ^ 2 * (2 - 4 * X - 2 * X ^ 2 - 4 * X ^ 3 + 2 * X ^ 4) : PowerSeries ℚ) = 4 * X - 12 * X ^ 2 - 8 * X ^ 3 - 20 * X ^ 4 + 12 * X ^ 5 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring


lemma hE0 : (8 * X ^ 2 - 44 * X ^ 3 + 56 * X ^ 4 + 108 * X ^ 6 - 164 * X ^ 7 - 64 * X ^ 8 - 144 * X ^ 9 + 84 * X ^ 10 + 4 * X ^ 11 + 32 * X ^ 12 - 24 * X ^ 13 + 4 * X ^ 14) * derivative ℚ G + (16 * X - 84 * X ^ 2 + 100 * X ^ 3 - 20 * X ^ 4 + 224 * X ^ 5 - 228 * X ^ 6 - 44 * X ^ 7 - 180 * X ^ 8 + 96 * X ^ 9 + 12 * X ^ 10 + 4 * X ^ 11 - 4 * X ^ 12) * G = 32 * X ^ 3 - 52 * X ^ 4 - 4 * X ^ 5 - 212 * X ^ 6 + 32 * X ^ 7 - 88 * X ^ 8 + 112 * X ^ 9 - 52 * X ^ 10 + 20 * X ^ 11 - 4 * X ^ 12 := by
  have h := ode S R (X ^ 2 * (2 - 4 * X - 2 * X ^ 2 - 4 * X ^ 3 + 2 * X ^ 4)) (-2 + 5 * X + X ^ 2 + X ^ 3 - 5 * X ^ 4 - X ^ 5 + X ^ 6) (2 - 3 * X - 2 * X ^ 2 - 2 * X ^ 3 + X ^ 4) G hS hG
  rw [dP, dQ, dD] at h
  unfold R at h
  rw [dDl] at h
  linear_combination h

lemma hE1 : (8 * X ^ 2 - 44 * X ^ 3 + 56 * X ^ 4 + 108 * X ^ 6 - 164 * X ^ 7 - 64 * X ^ 8 - 144 * X ^ 9 + 84 * X ^ 10 + 4 * X ^ 11 + 32 * X ^ 12 - 24 * X ^ 13 + 4 * X ^ 14) * derivative ℚ (derivative ℚ G) + (32 * X - 216 * X ^ 2 + 324 * X ^ 3 - 20 * X ^ 4 + 872 * X ^ 5 - 1376 * X ^ 6 - 556 * X ^ 7 - 1476 * X ^ 8 + 936 * X ^ 9 + 56 * X ^ 10 + 388 * X ^ 11 - 316 * X ^ 12 + 56 * X ^ 13) * derivative ℚ G + (16 - 168 * X + 300 * X ^ 2 - 80 * X ^ 3 + 1120 * X ^ 4 - 1368 * X ^ 5 - 308 * X ^ 6 - 1440 * X ^ 7 + 864 * X ^ 8 + 120 * X ^ 9 + 44 * X ^ 10 - 48 * X ^ 11) * G
    = 96 * X ^ 2 - 208 * X ^ 3 - 20 * X ^ 4 - 1272 * X ^ 5 + 224 * X ^ 6 - 704 * X ^ 7 + 1008 * X ^ 8 - 520 * X ^ 9 + 220 * X ^ 10 - 48 * X ^ 11 := by
  have h := congrArg (derivative ℚ) hE0
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero] at h
  push_cast at h
  linear_combination h


lemma hu : (8 - 44 * X + 56 * X ^ 2 + 108 * X ^ 4 - 164 * X ^ 5 - 64 * X ^ 6 - 144 * X ^ 7 + 84 * X ^ 8 + 4 * X ^ 9 + 32 * X ^ 10 - 24 * X ^ 11 + 4 * X ^ 12 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma hT : (-60283 * X ^ 2 - 60283 * X ^ 3 + 588710 * X ^ 4 - 32043 * X ^ 5 + 134686 * X ^ 6 - 514307 * X ^ 7 + 166729 * X ^ 8) * derivative ℚ (derivative ℚ G) + (138206 * X - 193939 * X ^ 2 + 85383 * X ^ 3 + 1799989 * X ^ 4 + 1797273 * X ^ 5 - 1290913 * X ^ 6 + 303815 * X ^ 7) * derivative ℚ G + (638110 + 163489 * X - 2924008 * X ^ 2 + 2957995 * X ^ 3 + 1077430 * X ^ 4 + 29643 * X ^ 5) * G - (793956 * X ^ 2 + 1728135 * X ^ 3 + 291942 * X ^ 4 + 29643 * X ^ 5) = 0 := by
  have hc : (X ^ 2 * (8 - 44 * X + 56 * X ^ 2 + 108 * X ^ 4 - 164 * X ^ 5 - 64 * X ^ 6 - 144 * X ^ 7 + 84 * X ^ 8 + 4 * X ^ 9 + 32 * X ^ 10 - 24 * X ^ 11 + 4 * X ^ 12) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu
  have hm : (X ^ 2 * (8 - 44 * X + 56 * X ^ 2 + 108 * X ^ 4 - 164 * X ^ 5 - 64 * X ^ 6 - 144 * X ^ 7 + 84 * X ^ 8 + 4 * X ^ 9 + 32 * X ^ 10 - 24 * X ^ 11 + 4 * X ^ 12)) ^ 2 * ((-60283 * X ^ 2 - 60283 * X ^ 3 + 588710 * X ^ 4 - 32043 * X ^ 5 + 134686 * X ^ 6 - 514307 * X ^ 7 + 166729 * X ^ 8) * derivative ℚ (derivative ℚ G) + (138206 * X - 193939 * X ^ 2 + 85383 * X ^ 3 + 1799989 * X ^ 4 + 1797273 * X ^ 5 - 1290913 * X ^ 6 + 303815 * X ^ 7) * derivative ℚ G + (638110 + 163489 * X - 2924008 * X ^ 2 + 2957995 * X ^ 3 + 1077430 * X ^ 4 + 29643 * X ^ 5) * G - (793956 * X ^ 2 + 1728135 * X ^ 3 + 291942 * X ^ 4 + 29643 * X ^ 5)) = 0 := by
    linear_combination (3034704 * X ^ 3 - 18724648 * X ^ 4 + 4627760 * X ^ 5 + 146295244 * X ^ 6 - 195725800 * X ^ 7 + 5104372 * X ^ 8 - 598466484 * X ^ 9 + 1008101496 * X ^ 10 + 18919180 * X ^ 11 + 970655132 * X ^ 12 - 1468634208 * X ^ 13 + 59628888 * X ^ 14 - 702222740 * X ^ 15 + 831559572 * X ^ 16 - 187597328 * X ^ 17 + 158540924 * X ^ 18 - 186861196 * X ^ 19 + 69032344 * X ^ 20 - 8121564 * X ^ 21) * hE0 + (-482264 * X ^ 4 + 2170188 * X ^ 5 + 3986284 * X ^ 6 - 29535432 * X ^ 7 + 28944576 * X ^ 8 - 8459200 * X ^ 9 + 108830960 * X ^ 10 - 123607488 * X ^ 11 - 4922496 * X ^ 12 - 165662052 * X ^ 13 + 145628820 * X ^ 14 - 14641728 * X ^ 15 + 94619384 * X ^ 16 - 82067568 * X ^ 17 + 19381832 * X ^ 18 - 19151544 * X ^ 19 + 18217440 * X ^ 20 - 6058724 * X ^ 21 + 666916 * X ^ 22) * hE1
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


lemma hTC : C (-60283 : ℚ) * (X ^ 2 * dn 2 (PowerSeries.mk a))
      + C (-60283 : ℚ) * (X ^ 3 * dn 2 (PowerSeries.mk a))
      + C (588710 : ℚ) * (X ^ 4 * dn 2 (PowerSeries.mk a))
      + C (-32043 : ℚ) * (X ^ 5 * dn 2 (PowerSeries.mk a))
      + C (134686 : ℚ) * (X ^ 6 * dn 2 (PowerSeries.mk a))
      + C (-514307 : ℚ) * (X ^ 7 * dn 2 (PowerSeries.mk a))
      + C (166729 : ℚ) * (X ^ 8 * dn 2 (PowerSeries.mk a))
      + C (138206 : ℚ) * (X ^ 1 * dn 1 (PowerSeries.mk a))
      + C (-193939 : ℚ) * (X ^ 2 * dn 1 (PowerSeries.mk a))
      + C (85383 : ℚ) * (X ^ 3 * dn 1 (PowerSeries.mk a))
      + C (1799989 : ℚ) * (X ^ 4 * dn 1 (PowerSeries.mk a))
      + C (1797273 : ℚ) * (X ^ 5 * dn 1 (PowerSeries.mk a))
      + C (-1290913 : ℚ) * (X ^ 6 * dn 1 (PowerSeries.mk a))
      + C (303815 : ℚ) * (X ^ 7 * dn 1 (PowerSeries.mk a))
      + C (638110 : ℚ) * (X ^ 0 * dn 0 (PowerSeries.mk a))
      + C (163489 : ℚ) * (X ^ 1 * dn 0 (PowerSeries.mk a))
      + C (-2924008 : ℚ) * (X ^ 2 * dn 0 (PowerSeries.mk a))
      + C (2957995 : ℚ) * (X ^ 3 * dn 0 (PowerSeries.mk a))
      + C (1077430 : ℚ) * (X ^ 4 * dn 0 (PowerSeries.mk a))
      + C (29643 : ℚ) * (X ^ 5 * dn 0 (PowerSeries.mk a))
      - (C (793956 : ℚ) * X ^ 2 + C (1728135 : ℚ) * X ^ 3 + C (291942 : ℚ) * X ^ 4
        + C (29643 : ℚ) * X ^ 5) = 0 := by
  have h := hT
  simp only [dn0, dn1, dn2, dn3]
  simp only [map_ofNat, map_neg, map_one]
  linear_combination h


lemma hrec (N : ℕ) :
    (-60283 * ((N : ℚ) + 6) ^ 2 + 198489 * ((N : ℚ) + 6) + 638110) * a (N + 6)
      + (-60283 * ((N : ℚ) + 6) ^ 2 - 13090 * ((N : ℚ) + 6) + 236862) * a (N + 5)
      + (588710 * ((N : ℚ) + 6) ^ 2 - 2858167 * ((N : ℚ) + 6) + 437486) * a (N + 4)
      + (-32043 * ((N : ℚ) + 6) ^ 2 + 2024290 * ((N : ℚ) + 6) - 2826488) * a (N + 3)
      + (134686 * ((N : ℚ) + 6) ^ 2 + 585099 * ((N : ℚ) + 6) - 3417942) * a (N + 2)
      + (-514307 * ((N : ℚ) + 6) ^ 2 + 4366464 * ((N : ℚ) + 6) - 8945002) * a (N + 1)
      + (166729 * ((N : ℚ) + 6) ^ 2 - 1863662 * ((N : ℚ) + 6) + 5179728) * a N = 0 := by
  have h := congrArg (coeff (N + 6)) hTC
  have e0_2 := coeff_term a 0 2 2 (N + 6) rfl (by omega)
  have e1_2 := coeff_term a 1 2 3 (N + 6) rfl (by omega)
  have e2_2 := coeff_term a 2 2 4 (N + 6) rfl (by omega)
  have e3_2 := coeff_term a 3 2 5 (N + 6) rfl (by omega)
  have e4_2 := coeff_term a 4 2 6 (N + 6) rfl (by omega)
  have e5_2 := coeff_term a 5 2 7 (N + 6) rfl (by omega)
  have e6_2 := coeff_term a 6 2 8 (N + 6) rfl (by omega)
  have e0_1 := coeff_term a 0 1 1 (N + 6) rfl (by omega)
  have e1_1 := coeff_term a 1 1 2 (N + 6) rfl (by omega)
  have e2_1 := coeff_term a 2 1 3 (N + 6) rfl (by omega)
  have e3_1 := coeff_term a 3 1 4 (N + 6) rfl (by omega)
  have e4_1 := coeff_term a 4 1 5 (N + 6) rfl (by omega)
  have e5_1 := coeff_term a 5 1 6 (N + 6) rfl (by omega)
  have e6_1 := coeff_term a 6 1 7 (N + 6) rfl (by omega)
  have e0_0 := coeff_term a 0 0 0 (N + 6) rfl (by omega)
  have e1_0 := coeff_term a 1 0 1 (N + 6) rfl (by omega)
  have e2_0 := coeff_term a 2 0 2 (N + 6) rfl (by omega)
  have e3_0 := coeff_term a 3 0 3 (N + 6) rfl (by omega)
  have e4_0 := coeff_term a 4 0 4 (N + 6) rfl (by omega)
  have e5_0 := coeff_term a 5 0 5 (N + 6) rfl (by omega)
  have s2 : coeff (N + 6) (X ^ 2 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s3 : coeff (N + 6) (X ^ 3 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s4 : coeff (N + 6) (X ^ 4 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have s5 : coeff (N + 6) (X ^ 5 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  have t1 : N + 6 - 1 = N + 5 := by omega
  have t2 : N + 6 - 2 = N + 4 := by omega
  have t3 : N + 6 - 3 = N + 3 := by omega
  have t4 : N + 6 - 4 = N + 2 := by omega
  have t5 : N + 6 - 5 = N + 1 := by omega
  have t6 : N + 6 - 6 = N := by omega
  simp only [LinearMap.map_add, LinearMap.map_sub, coeff_C_mul, e0_2, e1_2, e2_2, e3_2, e4_2, e5_2, e6_2, e0_1, e1_1, e2_1, e3_1, e4_1, e5_1, e6_1, e0_0, e1_0, e2_0, e3_0, e4_0, e5_0, s2, s3, s4, s5, LinearMap.map_zero,
    mul_zero, sub_zero, add_zero] at h
  simp only [t1, t2, t3, t4, t5, t6, Nat.sub_zero, df1, df2, df3, Nat.descFactorial_zero, Nat.cast_one,
    mul_one] at h
  push_cast at h
  linear_combination h

end OMA.P166290

theorem OMA.solution : type_of% @OMA.S_oeis_a166290.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 6 := ⟨n - 6, by omega⟩
  have h := OMA.P166290.hrec N
  have t1 : N + 6 - 1 = N + 5 := by omega
  have t2 : N + 6 - 2 = N + 4 := by omega
  have t3 : N + 6 - 3 = N + 3 := by omega
  have t4 : N + 6 - 4 = N + 2 := by omega
  have t5 : N + 6 - 5 = N + 1 := by omega
  have t6 : N + 6 - 6 = N := by omega
  simp only [t1, t2, t3, t4, t5, t6]
  push_cast
  linear_combination h
