import OMAStatements.S_oeis_a098521
import Mathlib

namespace OMA.P098521

open PowerSeries OMA.S_oeis_a098521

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
noncomputable def F : PowerSeries ℚ := ((-1 + 3 * X + 5 * X ^ 2 - 7 * X ^ 3) + (1 - 2 * X - 3 * X ^ 2) * S) * (8 - 16 * X - 56 * X ^ 2 : PowerSeries ℚ)⁻¹

lemma hD0 : constantCoeff (8 - 16 * X - 56 * X ^ 2 : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hF : (8 - 16 * X - 56 * X ^ 2) * F = (-1 + 3 * X + 5 * X ^ 2 - 7 * X ^ 3) + (1 - 2 * X - 3 * X ^ 2) * S := by
  unfold F
  rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ hD0, mul_one]

lemma a_eq (j : ℕ) : a j = coeff (j + 2) F := by
  unfold a F
  congr 1
  try ring


lemma hconj : constantCoeff ((-1 + 3 * X + 5 * X ^ 2 - 7 * X ^ 3) - (1 - 2 * X - 3 * X ^ 2) * S : PowerSeries ℚ) ≠ 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X, hS0]
  norm_num

lemma hFX : F = X ^ 2 * ((-16 * X ^ 2 + 32 * X ^ 3 + 112 * X ^ 4) * ((-1 + 3 * X + 5 * X ^ 2 - 7 * X ^ 3) - (1 - 2 * X - 3 * X ^ 2) * S : PowerSeries ℚ)⁻¹ * (8 - 16 * X - 56 * X ^ 2 : PowerSeries ℚ)⁻¹) := by
  have h1 := PowerSeries.mul_inv_cancel _ hconj
  have h2 := hS
  unfold F
  unfold R at h2
  have key : ((-1 + 3 * X + 5 * X ^ 2 - 7 * X ^ 3) + (1 - 2 * X - 3 * X ^ 2) * S) = X ^ 2 * ((-16 * X ^ 2 + 32 * X ^ 3 + 112 * X ^ 4) * ((-1 + 3 * X + 5 * X ^ 2 - 7 * X ^ 3) - (1 - 2 * X - 3 * X ^ 2) * S : PowerSeries ℚ)⁻¹) := by
    linear_combination (-((-1 + 3 * X + 5 * X ^ 2 - 7 * X ^ 3) + (1 - 2 * X - 3 * X ^ 2) * S)) * h1
      + (-((1 - 2 * X - 3 * X ^ 2 : PowerSeries ℚ) ^ 2) * ((-1 + 3 * X + 5 * X ^ 2 - 7 * X ^ 3) - (1 - 2 * X - 3 * X ^ 2) * S : PowerSeries ℚ)⁻¹) * h2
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

lemma hG : X ^ 2 * (8 - 16 * X - 56 * X ^ 2) * G = (-1 + 3 * X + 5 * X ^ 2 - 7 * X ^ 3) + (1 - 2 * X - 3 * X ^ 2) * S := by
  have e : X ^ 2 * (8 - 16 * X - 56 * X ^ 2) * G = (8 - 16 * X - 56 * X ^ 2) * (X ^ 2 * G) := by ring
  rw [e, hGF]
  exact hF

lemma dP : derivative ℚ (-1 + 3 * X + 5 * X ^ 2 - 7 * X ^ 3 : PowerSeries ℚ) = 3 + 10 * X - 21 * X ^ 2 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dQ : derivative ℚ (1 - 2 * X - 3 * X ^ 2 : PowerSeries ℚ) = -2 - 6 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dDl : derivative ℚ (1 - 2 * X - 7 * X ^ 2 : PowerSeries ℚ) = -2 - 14 * X := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring

lemma dD : derivative ℚ (X ^ 2 * (8 - 16 * X - 56 * X ^ 2) : PowerSeries ℚ) = 16 * X - 48 * X ^ 2 - 224 * X ^ 3 := by
  simp only [map_add, map_sub, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero]
  try push_cast
  try ring


lemma hODE : (16 * X ^ 2 - 96 * X ^ 3 - 80 * X ^ 4 + 960 * X ^ 5 + 368 * X ^ 6 - 2912 * X ^ 7 - 2352 * X ^ 8) * derivative ℚ G + (32 * X - 176 * X ^ 2 - 240 * X ^ 3 + 1760 * X ^ 4 + 1024 * X ^ 5 - 4144 * X ^ 6 - 2352 * X ^ 7) * G = 64 * X ^ 3 - 128 * X ^ 4 - 448 * X ^ 5 := by
  have h := ode S R (X ^ 2 * (8 - 16 * X - 56 * X ^ 2)) (-1 + 3 * X + 5 * X ^ 2 - 7 * X ^ 3) (1 - 2 * X - 3 * X ^ 2) G hS hG
  rw [dP, dQ, dD] at h
  unfold R at h
  rw [dDl] at h
  linear_combination h

lemma hu : (16 - 96 * X - 80 * X ^ 2 + 960 * X ^ 3 + 368 * X ^ 4 - 2912 * X ^ 5 - 2352 * X ^ 6 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero,
    constantCoeff_X] at h'
  norm_num at h'

lemma hT : (X - 4 * X ^ 2 - 6 * X ^ 3 + 20 * X ^ 4 + 21 * X ^ 5) * derivative ℚ G + (2 - 7 * X - 15 * X ^ 2 + 31 * X ^ 3 + 21 * X ^ 4) * G - (4 * X ^ 2) = 0 := by
  have h := hODE
  have hc : (X ^ 2 * (16 - 96 * X - 80 * X ^ 2 + 960 * X ^ 3 + 368 * X ^ 4 - 2912 * X ^ 5 - 2352 * X ^ 6) : PowerSeries ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu
  have hm : (X ^ 2 * (16 - 96 * X - 80 * X ^ 2 + 960 * X ^ 3 + 368 * X ^ 4 - 2912 * X ^ 5 - 2352 * X ^ 6)) * ((X - 4 * X ^ 2 - 6 * X ^ 3 + 20 * X ^ 4 + 21 * X ^ 5) * derivative ℚ G + (2 - 7 * X - 15 * X ^ 2 + 31 * X ^ 3 + 21 * X ^ 4) * G - (4 * X ^ 2)) = 0 := by
    linear_combination (X - 4 * X ^ 2 - 6 * X ^ 3 + 20 * X ^ 4 + 21 * X ^ 5) * h
  exact (mul_eq_zero.mp hm).resolve_left hc


lemma hTC : C (1 : ℚ) * (X ^ 1 * derivative ℚ G) + C (-4 : ℚ) * (X ^ 2 * derivative ℚ G)
      + C (-6 : ℚ) * (X ^ 3 * derivative ℚ G) + C (20 : ℚ) * (X ^ 4 * derivative ℚ G)
      + C (21 : ℚ) * (X ^ 5 * derivative ℚ G) + C (2 : ℚ) * G + C (-7 : ℚ) * (X ^ 1 * G)
      + C (-15 : ℚ) * (X ^ 2 * G) + C (31 : ℚ) * (X ^ 3 * G) + C (21 : ℚ) * (X ^ 4 * G)
      - (C (4 : ℚ) * X ^ 2) = 0 := by
  have h := hT
  simp only [map_ofNat, map_neg, map_one]
  linear_combination h


lemma hrec (N : ℕ) :
    (((N : ℚ) + 4) + 2) * a (N + 4) + (-4 * ((N : ℚ) + 4) - 3) * a (N + 3)
      + (-6 * ((N : ℚ) + 4) - 3) * a (N + 2) + (20 * ((N : ℚ) + 4) - 29) * a (N + 1)
      + (21 * ((N : ℚ) + 4) - 63) * a N = 0 := by
  have h := congrArg (coeff (N + 4)) hTC
  have e0 : coeff (N + 4) (X ^ 1 * derivative ℚ G) = a (N + 4) * ((N : ℚ) + 4) := by
    rw [show N + 4 = N + 3 + 1 from rfl, coeff_X_pow_mul, coeff_derivative, G, coeff_mk]
    push_cast
    ring
  have e1 : coeff (N + 4) (X ^ 2 * derivative ℚ G) = a (N + 3) * ((N : ℚ) + 3) := by
    rw [show N + 4 = N + 2 + 2 from rfl, coeff_X_pow_mul, coeff_derivative, G, coeff_mk]
    push_cast
    ring
  have e2 : coeff (N + 4) (X ^ 3 * derivative ℚ G) = a (N + 2) * ((N : ℚ) + 2) := by
    rw [show N + 4 = N + 1 + 3 from rfl, coeff_X_pow_mul, coeff_derivative, G, coeff_mk]
    push_cast
    ring
  have e3 : coeff (N + 4) (X ^ 4 * derivative ℚ G) = a (N + 1) * ((N : ℚ) + 1) := by
    rw [show N + 4 = N + 0 + 4 from rfl, coeff_X_pow_mul, coeff_derivative, G, coeff_mk]
    push_cast
    ring
  have e4 : coeff (N + 4) (X ^ 5 * derivative ℚ G) = a N * (N : ℚ) := by
    rcases N with _ | M
    · rw [coeff_X_pow_mul', if_neg (by omega)]
      simp
    · rw [show M + 1 + 4 = M + 5 from by omega, coeff_X_pow_mul, coeff_derivative, G, coeff_mk]
      push_cast
      ring
  have f0 : coeff (N + 4) G = a (N + 4) := by
    rw [G, coeff_mk]
  have f1 : coeff (N + 4) (X ^ 1 * G) = a (N + 3) := by
    rw [show N + 4 = N + 3 + 1 from rfl, coeff_X_pow_mul, G, coeff_mk]
  have f2 : coeff (N + 4) (X ^ 2 * G) = a (N + 2) := by
    rw [show N + 4 = N + 2 + 2 from rfl, coeff_X_pow_mul, G, coeff_mk]
  have f3 : coeff (N + 4) (X ^ 3 * G) = a (N + 1) := by
    rw [show N + 4 = N + 1 + 3 from rfl, coeff_X_pow_mul, G, coeff_mk]
  have f4 : coeff (N + 4) (X ^ 4 * G) = a N := by
    rw [coeff_X_pow_mul, G, coeff_mk]
  have s2 : coeff (N + 4) (X ^ 2 : PowerSeries ℚ) = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  simp only [LinearMap.map_add, LinearMap.map_sub, coeff_C_mul, e0, e1, e2, e3, e4, f0, f1, f2, f3, f4, s2, LinearMap.map_zero,
    mul_zero, sub_zero, add_zero] at h
  linear_combination h

end OMA.P098521

theorem OMA.solution : type_of% @OMA.S_oeis_a098521.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 4 := ⟨n - 4, by omega⟩
  have h := OMA.P098521.hrec N
  have t1 : N + 4 - 1 = N + 3 := by omega
  have t2 : N + 4 - 2 = N + 2 := by omega
  have t3 : N + 4 - 3 = N + 1 := by omega
  have t4 : N + 4 - 4 = N := by omega
  simp only [t1, t2, t3, t4]
  push_cast
  linear_combination h
