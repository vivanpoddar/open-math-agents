import OMAStatements.S_oeis_a112243
import Mathlib

open OMA.S_oeis_a112243 PowerSeries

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

lemma hf : (1 - 2 * X : ℚ⟦X⟧) * f = X + X ^ 2 := by
  unfold f
  linear_combination (X + X ^ 2 : ℚ⟦X⟧) * hinv

lemma f0 : constantCoeff f = 0 := by
  unfold f
  simp

lemma hfs : HasSubst f := HasSubst.of_constantCoeff_zero' f0

lemma df : (1 - 2 * X : ℚ⟦X⟧) ^ 2 * derivative ℚ f = 1 + 2 * X - 2 * X ^ 2 := by
  have h := congrArg (derivative ℚ) hf
  simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub, pow_one] at h
  linear_combination (1 - 2 * X) * h + 2 * hf

lemma dE : derivative ℚ E = E * derivative ℚ f := by
  unfold E
  rw [derivative_subst hfs, derivative_exp]

lemma ode : (1 - 2 * X : ℚ⟦X⟧) ^ 2 * (X * derivative ℚ E) = (X + 2 * X ^ 2 - 2 * X ^ 3) * E := by
  linear_combination (X * E) * df + ((1 - 2 * X) ^ 2 * X) * dE

lemma hTC : X * derivative ℚ E - C (4 : ℚ) * (X ^ 1 * (X * derivative ℚ E))
    + C (4 : ℚ) * (X ^ 2 * (X * derivative ℚ E)) - X ^ 1 * E - C (2 : ℚ) * (X ^ 2 * E)
    + C (2 : ℚ) * (X ^ 3 * E) = 0 := by
  simp only [map_ofNat]
  linear_combination ode

lemma hrec (N : ℕ) : ((N : ℚ) + 3) * coeff (N + 3) E - 4 * (((N : ℚ) + 2) * coeff (N + 2) E)
    + 4 * (((N : ℚ) + 1) * coeff (N + 1) E) - coeff (N + 2) E - 2 * coeff (N + 1) E
    + 2 * coeff N E = 0 := by
  have h := congrArg (coeff (N + 3)) hTC
  have e0 : coeff (N + 3) (X * derivative ℚ E) = ((N : ℚ) + 3) * coeff (N + 3) E := by
    rw [coeff_theta]
    push_cast
    ring
  have e1 : coeff (N + 3) (X ^ 1 * (X * derivative ℚ E)) = ((N : ℚ) + 2) * coeff (N + 2) E := by
    rw [show N + 3 = N + 2 + 1 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have e2 : coeff (N + 3) (X ^ 2 * (X * derivative ℚ E)) = ((N : ℚ) + 1) * coeff (N + 1) E := by
    rw [show N + 3 = N + 1 + 2 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have s1 : coeff (N + 3) (X ^ 1 * E) = coeff (N + 2) E := by
    rw [show N + 3 = N + 2 + 1 from rfl, coeff_X_pow_mul]
  have s2 : coeff (N + 3) (X ^ 2 * E) = coeff (N + 1) E := by
    rw [show N + 3 = N + 1 + 2 from rfl, coeff_X_pow_mul]
  have s3 : coeff (N + 3) (X ^ 3 * E) = coeff N E := by
    rw [coeff_X_pow_mul]
  simp only [map_add, map_sub, coeff_C_mul, e0, e1, e2, s1, s2, s3, map_zero] at h
  linear_combination h

end OMA.P

open OMA.P in
theorem OMA.solution : type_of% @OMA.S_oeis_a112243.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 3 := ⟨n - 3, by omega⟩
  have h := hrec N
  have t1 : N + 3 - 1 = N + 2 := by omega
  have t2 : N + 3 - 2 = N + 1 := by omega
  have t3 : N + 3 - 3 = N := by omega
  simp only [t1, t2, t3]
  unfold a
  rw [Nat.factorial_succ (N + 2), Nat.factorial_succ (N + 1), Nat.factorial_succ N]
  push_cast
  linear_combination (((N : ℚ) + 2) * ((N : ℚ) + 1) * (N.factorial : ℚ)) * h
