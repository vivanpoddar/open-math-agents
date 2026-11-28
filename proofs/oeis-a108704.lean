import OMAStatements.S_oeis_a108704
import Mathlib

open OMA.S_oeis_a108704 PowerSeries

namespace OMA.P108704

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

/-- the inner series x^2/2 -/
noncomputable def g : ℚ⟦X⟧ := C (1 / 2 : ℚ) * X ^ 2

lemma g0 : constantCoeff g = 0 := by
  unfold g
  simp

lemma hgs : HasSubst g := HasSubst.of_constantCoeff_zero' g0

lemma two_g : (2 : ℚ⟦X⟧) * g = X ^ 2 := by
  unfold g
  rw [show (2 : ℚ⟦X⟧) = C (2 : ℚ) from (map_ofNat C 2).symm, ← mul_assoc, ← map_mul]
  norm_num

lemma dg : derivative ℚ g = X := by
  have h := congrArg (derivative ℚ) two_g
  simp only [Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul, nsmul_eq_mul,
    dOfNat, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero, add_zero, mul_one] at h
  have h2 : (2 : ℚ⟦X⟧) * (derivative ℚ g - X) = 0 := by linear_combination h
  have h9 : (2 : PowerSeries ℚ) ≠ 0 := by
    intro h9
    rw [show (2 : PowerSeries ℚ) = C (2 : ℚ) from (map_ofNat C 2).symm] at h9
    have := congrArg (coeff 0) h9
    simp at this
  have h3 := (mul_eq_zero.mp h2).resolve_left h9
  linear_combination h3

lemma dE : derivative ℚ E = E * X := by
  have : E = (exp ℚ).subst g := rfl
  rw [this, derivative_subst hgs, derivative_exp, dg]

lemma dR (R : ℚ⟦X⟧) (hR : R ^ 2 * (1 - 2 * X) = 1) : (1 - 2 * X) * derivative ℚ R = R := by
  have h := congrArg (derivative ℚ) hR
  simp only [map_sub, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul, nsmul_eq_mul,
    dOfNat, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero, add_zero, mul_one,
    Derivation.map_one_eq_zero, zero_sub] at h
  have hR0 : R ≠ 0 := by
    rintro rfl
    simp at hR
  have h9 : (2 : PowerSeries ℚ) ≠ 0 := by
    intro h9
    rw [show (2 : PowerSeries ℚ) = C (2 : ℚ) from (map_ofNat C 2).symm] at h9
    have := congrArg (coeff 0) h9
    simp at this
  have h2 : (2 : ℚ⟦X⟧) * (R * ((1 - 2 * X) * derivative ℚ R - R)) = 0 := by linear_combination h
  have h3 := (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left h9)).resolve_left hR0
  linear_combination h3

lemma ode (R : ℚ⟦X⟧) (hR : R ^ 2 * (1 - 2 * X) = 1) :
    derivative ℚ (E * R) - C (2 : ℚ) * (X * derivative ℚ (E * R))
      - E * R - X ^ 1 * (E * R) + C (2 : ℚ) * (X ^ 2 * (E * R)) = 0 := by
  have h1 := dR R hR
  rw [Derivation.leibniz, dE]
  simp only [smul_eq_mul, map_ofNat]
  linear_combination E * h1

lemma hrec (R : ℚ⟦X⟧) (hR : R ^ 2 * (1 - 2 * X) = 1) (N : ℕ) :
    ((N : ℚ) + 3) * coeff (N + 3) (E * R) - 2 * (((N : ℚ) + 2) * coeff (N + 2) (E * R))
      - coeff (N + 2) (E * R) - coeff (N + 1) (E * R) + 2 * coeff N (E * R) = 0 := by
  have h := congrArg (coeff (N + 2)) (ode R hR)
  have e0 : coeff (N + 2) (derivative ℚ (E * R)) = ((N : ℚ) + 3) * coeff (N + 3) (E * R) := by
    rw [coeff_derivative]
    push_cast
    ring
  have e1 : coeff (N + 2) (X * derivative ℚ (E * R)) = ((N : ℚ) + 2) * coeff (N + 2) (E * R) := by
    rw [coeff_theta]
    push_cast
    ring
  have s1 : coeff (N + 2) (X ^ 1 * (E * R)) = coeff (N + 1) (E * R) := by
    rw [show N + 2 = N + 1 + 1 from rfl, coeff_X_pow_mul]
  have s2 : coeff (N + 2) (X ^ 2 * (E * R)) = coeff N (E * R) := by
    rw [coeff_X_pow_mul]
  simp only [map_add, map_sub, coeff_C_mul, e0, e1, s1, s2, map_zero] at h
  linear_combination h

end OMA.P108704

theorem OMA.solution : type_of% @OMA.S_oeis_a108704.main := by
  intro R hR _ n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 3 := ⟨n - 3, by omega⟩
  have t1 : N + 3 - 1 = N + 2 := by omega
  have t2 : N + 3 - 2 = N + 1 := by omega
  have t3 : N + 3 - 3 = N := by omega
  rw [t1, t2, t3]
  have h := OMA.P108704.hrec R hR N
  have f3 : ((N + 3).factorial : ℚ) = ((N : ℚ) + 3) * (((N : ℚ) + 2) * (((N : ℚ) + 1) * (N.factorial : ℚ))) := by
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have f2 : ((N + 2).factorial : ℚ) = ((N : ℚ) + 2) * (((N : ℚ) + 1) * (N.factorial : ℚ)) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have f1 : ((N + 1).factorial : ℚ) = ((N : ℚ) + 1) * (N.factorial : ℚ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [f3, f2, f1]
  push_cast
  linear_combination (((N : ℚ) + 2) * ((N : ℚ) + 1) * (N.factorial : ℚ)) * h
