import OMAStatements.S_oeis_a014533
import Mathlib

open OMA.S_oeis_a014533 Polynomial

namespace OMA.P

/-- trinomial coefficients -/
noncomputable def c (m j : ℕ) : ℤ := ((1 + X + X ^ 2 : ℤ[X]) ^ m).coeff j

lemma cB (m j : ℕ) : c (m + 1) (j + 2) = c m (j + 2) + c m (j + 1) + c m j := by
  unfold c
  rw [pow_succ, mul_add, mul_add, mul_one, coeff_add, coeff_add, coeff_mul_X, coeff_mul_X_pow]

lemma coeff_theta (p : ℤ[X]) (k : ℕ) : (X * derivative p).coeff k = (k : ℤ) * p.coeff k := by
  rcases k with _ | k
  · simp
  · rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

lemma hd (m : ℕ) : (1 + X + X ^ 2 : ℤ[X]) * derivative ((1 + X + X ^ 2 : ℤ[X]) ^ m)
    = C (m : ℤ) * ((1 + X + X ^ 2 : ℤ[X]) ^ m + C 2 * (X * (1 + X + X ^ 2 : ℤ[X]) ^ m)) := by
  rcases m with _ | k
  · simp
  · have hp : derivative (1 + X + X ^ 2 : ℤ[X]) = 1 + C 2 * X := by
      simp only [derivative_add, derivative_one, derivative_X, derivative_X_pow, zero_add]
      norm_num
    rw [derivative_pow, hp]
    simp only [Nat.add_sub_cancel]
    push_cast
    ring

lemma cA (m j : ℕ) : ((j : ℤ) + 2) * c m (j + 2) + ((j : ℤ) + 1) * c m (j + 1) + (j : ℤ) * c m j
    = (m : ℤ) * c m (j + 1) + 2 * (m : ℤ) * c m j := by
  have h := congrArg (fun p : ℤ[X] => p.coeff (j + 1)) (hd m)
  have e : (1 + X + X ^ 2 : ℤ[X]) * derivative ((1 + X + X ^ 2 : ℤ[X]) ^ m)
      = derivative ((1 + X + X ^ 2 : ℤ[X]) ^ m)
        + X * derivative ((1 + X + X ^ 2 : ℤ[X]) ^ m)
        + X * (X * derivative ((1 + X + X ^ 2 : ℤ[X]) ^ m)) := by ring
  simp only [e, coeff_add, coeff_C_mul, coeff_X_mul, coeff_theta, coeff_derivative] at h
  unfold c
  push_cast at h ⊢
  linear_combination h

end OMA.P

open OMA.P in
theorem OMA.solution : type_of% @OMA.S_oeis_a014533.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have t1 : k + 2 - 1 = k + 1 := by omega
  have t2 : k + 2 - 2 = k := by omega
  rw [t1, t2]
  have a2 : aSeq (k + 2) = c (k + 5) (k + 9) := rfl
  have a1 : aSeq (k + 1) = c (k + 4) (k + 8) := rfl
  have a0 : aSeq k = c (k + 3) (k + 7) := rfl
  rw [a2, a1, a0]
  have B1 := cB (k + 4) (k + 7)
  have B2 := cB (k + 3) (k + 6)
  have B3 := cB (k + 3) (k + 5)
  have A1 := cA (k + 4) (k + 7)
  have A2 := cA (k + 3) (k + 5)
  have A3 := cA (k + 3) (k + 6)
  push_cast at A1 A2 A3 ⊢
  linear_combination (16 - ((k : ℤ) + 5) ^ 2) * B1 + (((k : ℤ) + 5) ^ 2 + 3 * ((k : ℤ) + 5)) * B2
    + (-2 * ((k : ℤ) + 5) ^ 2 + 8 * ((k : ℤ) + 5)) * B3 + (4 - ((k : ℤ) + 5)) * A1
    + 2 * ((k : ℤ) + 5) * A2 + ((k : ℤ) + 5) * A3
