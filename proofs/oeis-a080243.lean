import OMAStatements.S_oeis_a080243
import Mathlib

/-!
Proof of Mathar's recurrence for A080243 (signed little Schroeder numbers).

Let S be the generating function of the large Schroeder numbers. Mathlib proves
S = 1 + X S + X S^2. Differentiating and eliminating S^2 gives the linear equation
X (1 - 6 X + X^2) S' = (3 X - 1) S + 1 + X, whose coefficient of X^(n+2) is
(n + 3) L(n+2) = (6 n + 9) L(n+1) - n L(n). Halving gives the recurrence for the
little Schroeder numbers, and the signs (-1)^n turn it into the stated one.
-/

namespace OMA.P080243


open PowerSeries

/-- The generating function of the large Schroeder numbers, over the integers. -/
noncomputable def S : PowerSeries ℤ :=
  PowerSeries.map (Nat.castRingHom ℤ) PowerSeries.largeSchroderSeries

lemma coeff_S (n : ℕ) : coeff n S = (Nat.largeSchroder n : ℤ) := by
  simp [S]

lemma S_eq : S = 1 + X * S + X * S ^ 2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℤ))
    PowerSeries.largeSchroderSeries_eq_one_add_X_mul_largeSchroderSeries_add_X_mul_largeSchroderSeries_sq
  simpa [S] using h

lemma dS_eq : derivative ℤ S =
    S + X * derivative ℤ S + S ^ 2 + 2 * X * S * derivative ℤ S := by
  have h := congrArg (derivative ℤ) S_eq
  simp only [map_add, Derivation.leibniz, derivative_one, derivative_X, smul_eq_mul,
    Derivation.leibniz_pow] at h
  linear_combination h

lemma key : X * derivative ℤ S - 6 * (X * (X * derivative ℤ S))
    + X * (X * (X * derivative ℤ S)) = 3 * (X * S) - S + 1 + X := by
  have he := S_eq
  have hd := dS_eq
  linear_combination (2 - (1 - X - 2 * X * S) + 4 * X ^ 2 * derivative ℤ S) * he
    + X * (1 - X - 2 * X * S) * hd

lemma large_rec (n : ℕ) :
    ((n : ℤ) + 3) * Nat.largeSchroder (n + 2)
      = (6 * (n : ℤ) + 9) * Nat.largeSchroder (n + 1) - n * Nat.largeSchroder n := by
  have h := congrArg (coeff (n + 2)) key
  have h6 : coeff (n + 2) ((6 : PowerSeries ℤ) * (X * (X * derivative ℤ S)))
      = 6 * coeff (n + 2) (X * (X * derivative ℤ S)) := by
    have : (6 : PowerSeries ℤ) = C (6 : ℤ) := by simp
    rw [this, coeff_C_mul]
  have h3 : coeff (n + 2) ((3 : PowerSeries ℤ) * (X * S)) = 3 * coeff (n + 2) (X * S) := by
    have : (3 : PowerSeries ℤ) = C (3 : ℤ) := by simp
    rw [this, coeff_C_mul]
  have hX3 : coeff (n + 2) (X * (X * (X * derivative ℤ S)))
      = (n : ℤ) * Nat.largeSchroder n := by
    rw [coeff_succ_X_mul, coeff_succ_X_mul]
    cases n with
    | zero => simp
    | succ k => rw [coeff_succ_X_mul, coeff_derivative, coeff_S]; push_cast; ring
  rw [map_add, map_sub, map_add, map_add, map_sub, h6, h3, hX3] at h
  simp only [coeff_succ_X_mul, coeff_derivative, coeff_S, coeff_one, coeff_X] at h
  simp at h
  linear_combination h

end OMA.P080243

theorem OMA.solution : type_of% @OMA.S_oeis_a080243.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h := OMA.P080243.large_rec m
  have h2 : (2 : ℤ) * Nat.smallSchroder (m + 3) = Nat.largeSchroder (m + 2) := by
    exact_mod_cast Nat.two_mul_smallSchroder_succ (n := m + 2) (by omega)
  have h1 : (2 : ℤ) * Nat.smallSchroder (m + 2) = Nat.largeSchroder (m + 1) := by
    exact_mod_cast Nat.two_mul_smallSchroder_succ (n := m + 1) (by omega)
  have h0 : (m : ℤ) * (2 * Nat.smallSchroder (m + 1)) = m * Nat.largeSchroder m := by
    cases m with
    | zero => simp
    | succ k =>
      have := Nat.two_mul_smallSchroder_succ (n := k + 1) (by omega)
      congr 1
      exact_mod_cast this
  simp only [OMA.S_oeis_a080243.a, Nat.add_sub_cancel]
  have e1 : m + 2 - 1 = m + 1 := by omega
  rw [e1]
  have key : (2 : ℤ) * (((m : ℤ) + 3) * Nat.smallSchroder (m + 3)
      - 3 * (2 * (m : ℤ) + 3) * Nat.smallSchroder (m + 2) + m * Nat.smallSchroder (m + 1)) = 0 := by
    linear_combination ((m : ℤ) + 3) * h2 - 3 * (2 * (m : ℤ) + 3) * h1 + h0 + h
  have key' : ((m : ℤ) + 3) * Nat.smallSchroder (m + 3)
      - 3 * (2 * (m : ℤ) + 3) * Nat.smallSchroder (m + 2) + m * Nat.smallSchroder (m + 1) = 0 := by
    have := mul_eq_zero.mp key
    rcases this with h' | h'
    · norm_num at h'
    · exact h'
  push_cast
  have p2 : ((-1 : ℤ)) ^ (m + 2) = (-1) ^ m := by ring
  have p1 : ((-1 : ℤ)) ^ (m + 1) = -(-1) ^ m := by ring
  rw [p2, p1]
  linear_combination ((-1 : ℤ)) ^ m * key'
