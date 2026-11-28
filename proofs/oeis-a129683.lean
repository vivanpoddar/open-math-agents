import OMAStatements.S_oeis_a129683
import Mathlib

open OMA.S_oeis_a129683 PowerSeries

namespace OMA.P

lemma dOfNat (m : ℕ) [m.AtLeastTwo] : derivative ℚ (ofNat(m) : PowerSeries ℚ) = 0 := by
  rw [← Nat.cast_ofNat (R := PowerSeries ℚ)]
  exact Derivation.map_natCast _ _

lemma coeff_theta (F : PowerSeries ℚ) (k : ℕ) :
    coeff k (X * derivative ℚ F) = (k : ℚ) * coeff k F := by
  rcases k with _ | k
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

lemma hinv : (1 - 2 * X : ℚ⟦X⟧) * (1 - 2 * X : ℚ⟦X⟧)⁻¹ = 1 := by
  apply PowerSeries.mul_inv_cancel
  simp

/-- (1 - 2X) I' = 2 I for I = (1 - 2X)^(-1) -/
lemma dI : (1 - 2 * X : ℚ⟦X⟧) * derivative ℚ ((1 - 2 * X : ℚ⟦X⟧)⁻¹) = 2 * (1 - 2 * X : ℚ⟦X⟧)⁻¹ := by
  have h := congrArg (derivative ℚ) hinv
  simp only [map_sub, Derivation.leibniz, derivative_X, smul_eq_mul, dOfNat,
    Derivation.map_one_eq_zero] at h
  linear_combination h

lemma hf : (1 - 2 * X : ℚ⟦X⟧) * f = 2 * X := by
  unfold f
  linear_combination (2 * X : ℚ⟦X⟧) * hinv

lemma f0 : constantCoeff f = 0 := by
  unfold f
  simp

lemma hfs : HasSubst f := HasSubst.of_constantCoeff_zero' f0

lemma df : (1 - 2 * X : ℚ⟦X⟧) ^ 2 * derivative ℚ f = 2 := by
  have h := congrArg (derivative ℚ) hf
  simp only [map_add, map_sub, map_neg, Derivation.leibniz, derivative_X, smul_eq_mul, dOfNat,
    Derivation.map_one_eq_zero] at h
  linear_combination (1 - 2 * X) * h + 2 * hf

lemma dY : derivative ℚ ((exp ℚ).subst f) = (exp ℚ).subst f * derivative ℚ f := by
  rw [derivative_subst hfs, derivative_exp]

lemma ode : (1 - 2 * X : ℚ⟦X⟧) ^ 2 * (X * derivative ℚ E) = (4 * X - 4 * X ^ 2) * E := by
  have hE : derivative ℚ E = derivative ℚ ((1 - 2 * X : ℚ⟦X⟧)⁻¹) * (exp ℚ).subst f + (1 - 2 * X : ℚ⟦X⟧)⁻¹ * ((exp ℚ).subst f * derivative ℚ f) := by
    unfold E
    simp only [map_neg, Derivation.leibniz, smul_eq_mul, dY]
    ring
  rw [hE]
  unfold E
  linear_combination (X * (1 - 2 * X) * (exp ℚ).subst f) * dI + (X * (1 - 2 * X : ℚ⟦X⟧)⁻¹ * (exp ℚ).subst f) * df

lemma hTC : X * derivative ℚ E - C (4 : ℚ) * (X ^ 1 * (X * derivative ℚ E)) + C (4 : ℚ) * (X ^ 2 * (X * derivative ℚ E)) - C (4 : ℚ) * (X ^ 1 * E) + C (4 : ℚ) * (X ^ 2 * E) = 0 := by
  simp only [map_ofNat]
  linear_combination ode

lemma hrec (N : ℕ) : ((N : ℚ) + 2) * coeff (N + 2) E - 4 * (((N : ℚ) + 1) * coeff (N + 1) E) + 4 * ((N : ℚ) * coeff N E) - 4 * coeff (N + 1) E + 4 * coeff N E = 0 := by
  have h := congrArg (coeff (N + 2)) hTC
  have e0 : coeff (N + 2) (X * derivative ℚ E) = ((N : ℚ) + 2) * coeff (N + 2) E := by
    rw [coeff_theta]
    push_cast
    ring
  have e1 : coeff (N + 2) (X ^ 1 * (X * derivative ℚ E)) = ((N : ℚ) + 1) * coeff (N + 1) E := by
    rw [show N + 2 = N + 1 + 1 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e2 : coeff (N + 2) (X ^ 2 * (X * derivative ℚ E)) = (N : ℚ) * coeff N E := by
    rw [coeff_X_pow_mul, coeff_theta]
  have s1 : coeff (N + 2) (X ^ 1 * E) = coeff (N + 1) E := by
    rw [show N + 2 = N + 1 + 1 from rfl, coeff_X_pow_mul]
  have s2 : coeff (N + 2) (X ^ 2 * E) = coeff N E := by
    rw [coeff_X_pow_mul]
  simp only [map_add, map_sub, coeff_C_mul, e0, e1, e2, s1, s2, map_zero] at h
  linear_combination h

end OMA.P

open OMA.P in
theorem OMA.solution : type_of% @OMA.S_oeis_a129683.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
  have h := hrec N
  have t1 : N + 2 - 1 = N + 1 := by omega
  have t2 : N + 2 - 2 = N := by omega
  simp only [t1, t2]
  unfold a
  rw [Nat.factorial_succ (N + 1), Nat.factorial_succ N]
  push_cast
  linear_combination (((N : ℚ) + 1) * (N.factorial : ℚ)) * h
