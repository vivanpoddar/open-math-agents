import OMAStatements.S_oeis_a110491
import Mathlib

namespace OMA.P110491

open PowerSeries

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

lemma two_ne : (2 : PowerSeries ℚ) ≠ 0 := by
  intro h9
  rw [show (2 : PowerSeries ℚ) = C (2 : ℚ) from (map_ofNat C 2).symm] at h9
  have := congrArg (coeff 0) h9
  simp at this

/-- the differential equation (1 - 4 x^2) Y' = 2 Y -/
lemma ode (Y : PowerSeries ℚ) (hY : Y ^ 2 * (1 - 2 * X) = 1 + 2 * X) :
    (1 - 4 * X ^ 2) * derivative ℚ Y = 2 * Y := by
  have h := congrArg (derivative ℚ) hY
  simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul,
    nsmul_eq_mul, dOfNat, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero, add_zero, mul_one,
    Derivation.map_one_eq_zero, zero_sub, zero_add] at h
  have h2 : (2 : PowerSeries ℚ) * ((1 - 4 * X ^ 2) * derivative ℚ Y - 2 * Y) = 0 := by
    linear_combination (-2 * (1 - 2 * X) * derivative ℚ Y + 2 * Y) * hY + (Y * (1 - 2 * X)) * h
  have h3 := (mul_eq_zero.mp h2).resolve_left two_ne
  linear_combination h3

lemma hrec (Y : PowerSeries ℚ) (hY : Y ^ 2 * (1 - 2 * X) = 1 + 2 * X) (N : ℕ) :
    ((N : ℚ) + 2) * coeff (N + 2) Y - 4 * ((N : ℚ) * coeff N Y) - 2 * coeff (N + 1) Y = 0 := by
  have h0 := ode Y hY
  have hT : X * derivative ℚ Y - C (4 : ℚ) * (X ^ 2 * (X * derivative ℚ Y)) - C (2 : ℚ) * (X ^ 1 * Y) = 0 := by
    simp only [map_ofNat]
    linear_combination X * h0
  have h := congrArg (coeff (N + 2)) hT
  have e0 : coeff (N + 2) (X * derivative ℚ Y) = ((N : ℚ) + 2) * coeff (N + 2) Y := by
    rw [coeff_theta]
    push_cast
    ring
  have e1 : coeff (N + 2) (X ^ 2 * (X * derivative ℚ Y)) = (N : ℚ) * coeff N Y := by
    rw [coeff_X_pow_mul, coeff_theta]
  have s1 : coeff (N + 2) (X ^ 1 * Y) = coeff (N + 1) Y := by
    rw [show N + 2 = N + 1 + 1 from rfl, coeff_X_pow_mul]
  simp only [map_add, map_sub, coeff_C_mul, e0, e1, s1, map_zero] at h
  linear_combination h

end OMA.P110491

theorem OMA.solution : type_of% @OMA.S_oeis_a110491.main := by
  intro Y hY _ n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
  have t1 : N + 2 - 1 = N + 1 := by omega
  have t2 : N + 2 - 2 = N := by omega
  rw [t1, t2]
  have h := OMA.P110491.hrec Y hY N
  have f2 : ((N + 2).factorial : ℚ) = ((N : ℚ) + 2) * (((N : ℚ) + 1) * (N.factorial : ℚ)) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have f1 : ((N + 1).factorial : ℚ) = ((N : ℚ) + 1) * (N.factorial : ℚ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [f2, f1]
  push_cast
  linear_combination (((N : ℚ) + 1) * (N.factorial : ℚ)) * h
