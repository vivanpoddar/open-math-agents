import OMAStatements.S_oeis_a103821
import Mathlib

/-!
Proof of Mathar's recurrence for A103821.

Let B be the generating function of the central binomial coefficients; from the Catalan equation
c = 1 + X c^2 and B = (X c)' one gets B^2 (1 - 4X) = 1. The differences d(n) = a(n) - a(n-1) are the
coefficients of D = B(X + X^2), so D^2 (1 - 4X - 4X^2) = 1. Differentiating gives
(1 - 4X - 4X^2) D' = (2 + 4X) D, that is n d(n) = (4n - 2) d(n-1) + 4 (n-1) d(n-2), which is the
stated recurrence written with d(n) = a(n) - a(n-1).
-/

namespace OMA.P821

open PowerSeries

/-- The Catalan generating function over the integers. -/
noncomputable def Cz : PowerSeries ℤ := PowerSeries.mk fun n => (catalan n : ℤ)

lemma hC : Cz = 1 + X * Cz ^ 2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℤ))
    PowerSeries.catalanSeries_sq_mul_X_add_one
  have hm : PowerSeries.map (Nat.castRingHom ℤ) PowerSeries.catalanSeries = Cz := by
    ext n
    simp [Cz, PowerSeries.catalanSeries]
  simp only [map_add, map_mul, map_pow, map_one, PowerSeries.map_X, hm] at h
  linear_combination (-1 : PowerSeries ℤ) * h

lemma hC' : derivative ℤ Cz = Cz ^ 2 + 2 * X * Cz * derivative ℤ Cz := by
  have h := congrArg (derivative ℤ) hC
  simp only [map_add, Derivation.leibniz, derivative_X, smul_eq_mul, nsmul_eq_mul,
    Derivation.leibniz_pow, Derivation.map_one_eq_zero] at h
  push_cast at h
  linear_combination h

/-- The generating function of the central binomial coefficients. -/
noncomputable def B : PowerSeries ℤ := PowerSeries.mk fun n => ((2 * n).choose n : ℤ)

lemma hBC : B = Cz + X * derivative ℤ Cz := by
  ext n
  rcases n with _ | m
  · simp [B, Cz]
  · rw [LinearMap.map_add, coeff_succ_X_mul, coeff_derivative]
    simp only [B, Cz, coeff_mk]
    have h := succ_mul_catalan_eq_centralBinom (m + 1)
    rw [Nat.centralBinom] at h
    have h' : (((m + 1 + 1) * catalan (m + 1) : ℕ) : ℤ) = ((2 * (m + 1)).choose (m + 1) : ℤ) := by
      rw [h]
    push_cast at h' ⊢
    linear_combination (-1 : ℤ) * h'

lemma hB1 : B * (1 - 2 * X * Cz) = 1 := by
  rw [hBC]
  have h1 := hC
  have h2 := hC'
  linear_combination h1 + X * h2

lemma hB : B ^ 2 * (1 - 4 * X) = 1 := by
  have hp := hB1
  have h1 := hC
  linear_combination (B * (1 - 2 * X * Cz) - 1 + 2) * hp + 4 * X * B ^ 2 * h1

/-- The substituted series X + X^2. -/
noncomputable def v : PowerSeries ℤ := X + X ^ 2

lemma hv : HasSubst v := HasSubst.of_constantCoeff_zero' (by simp [v])

/-- The composition of the central binomial series with X + X^2. -/
noncomputable def D : PowerSeries ℤ := B.subst v

lemma hD : D ^ 2 * (1 - 4 * X - 4 * X ^ 2) = 1 := by
  have h := congrArg (PowerSeries.subst v) hB
  have h1 : (1 : PowerSeries ℤ).subst v = 1 := by
    rw [← coe_substAlgHom hv]
    exact map_one _
  have h4 : ((1 : PowerSeries ℤ) - 4 * X).subst v = 1 - 4 * v := by
    rw [← coe_substAlgHom hv]
    simp only [map_sub, map_mul, map_one, map_ofNat, substAlgHom_X]
  rw [subst_mul hv, subst_pow hv, h4, h1] at h
  have hv2 : v = X + X ^ 2 := rfl
  unfold D
  rw [hv2] at h ⊢
  linear_combination h

lemma hD' : C 2 * derivative ℤ D - C 8 * (X * derivative ℤ D) - C 8 * (X ^ 2 * derivative ℤ D)
    - C 4 * D - C 8 * (X * D) = 0 := by
  have hw := hD
  have hz := congrArg (derivative ℤ) hD
  simp only [map_add, map_sub, Derivation.leibniz, derivative_X, smul_eq_mul, nsmul_eq_mul,
    Derivation.leibniz_pow, Derivation.map_one_eq_zero] at hz
  have h4 : derivative ℤ (4 : PowerSeries ℤ) = 0 := by
    have e : (4 : PowerSeries ℤ) = C 4 := by simp
    rw [e, derivative_C]
  rw [h4] at hz
  push_cast at hz
  simp only [map_ofNat]
  linear_combination (D * (1 - 4 * X - 4 * X ^ 2)) * hz
    - (2 * (1 - 4 * X - 4 * X ^ 2) * derivative ℤ D + (-4 - 8 * X) * D) * hw

lemma coeff_v_pow (k n : ℕ) : coeff n (v ^ k)
    = if k ≤ n then (k.choose (n - k) : ℤ) else 0 := by
  have e : v ^ k = X ^ k
      * (((Polynomial.X + Polynomial.C (1 : ℤ)) ^ k : Polynomial ℤ) : PowerSeries ℤ) := by
    rw [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C]
    unfold v
    have e2 : (X : PowerSeries ℤ) + X ^ 2 = X * (X + PowerSeries.C 1) := by
      simp only [map_one]
      ring
    rw [e2, mul_pow]
  rw [e, coeff_X_pow_mul']
  split_ifs with h
  · rw [Polynomial.coeff_coe, Polynomial.coeff_X_add_C_pow]
    simp
  · rfl

/-- The coefficients of D. -/
def d (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), ((2 * k).choose k : ℤ) * (k.choose (n - k) : ℤ)

lemma coeff_D (n : ℕ) : coeff n D = d n := by
  unfold D d
  rw [coeff_subst' hv, finsum_eq_sum_of_support_subset (s := Finset.range (n + 1))]
  · apply Finset.sum_congr rfl
    intro k hk
    have hk' : k < n + 1 := Finset.mem_range.mp hk
    rw [coeff_v_pow, if_pos (by omega)]
    simp only [B, coeff_mk, smul_eq_mul]
  · intro j hj
    simp only [Function.mem_support, ne_eq] at hj
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hcon
    apply hj
    rw [coeff_v_pow, if_neg (by omega)]
    simp

lemma d_rec (N : ℕ) :
    ((N : ℤ) + 3) * d (N + 3) = (4 * (N : ℤ) + 10) * d (N + 2) + (4 * (N : ℤ) + 8) * d (N + 1) := by
  have h := congrArg (coeff (N + 2)) hD'
  have c0 : coeff (N + 2) (derivative ℤ D) = d (N + 3) * ((N : ℤ) + 3) := by
    rw [coeff_derivative, coeff_D]; push_cast; ring
  have c1 : coeff (N + 2) (X * derivative ℤ D) = d (N + 2) * ((N : ℤ) + 2) := by
    rw [coeff_succ_X_mul, coeff_derivative, coeff_D]; push_cast; ring
  have c2 : coeff (N + 2) (X ^ 2 * derivative ℤ D) = d (N + 1) * ((N : ℤ) + 1) := by
    rw [coeff_X_pow_mul, coeff_derivative, coeff_D]
  have g0 : coeff (N + 2) D = d (N + 2) := coeff_D _
  have g1 : coeff (N + 2) (X * D) = d (N + 1) := by
    rw [coeff_succ_X_mul, coeff_D]
  simp only [LinearMap.map_sub, coeff_C_mul, c0, c1, c2, g0, g1, LinearMap.map_zero] at h
  linarith

lemma a_succ (n : ℕ) : OMA.S_oeis_a103821.a (n + 1) = OMA.S_oeis_a103821.a n + d (n + 1) := by
  unfold OMA.S_oeis_a103821.a d
  rw [Finset.sum_range_succ, Finset.sum_range_succ (n := n + 1)]
  have h : ∀ k ∈ Finset.range (n + 1),
      ((2 * k).choose k : ℤ) * ∑ i ∈ Finset.Icc k (n + 1), (k.choose (i - k) : ℤ)
      = ((2 * k).choose k : ℤ) * ∑ i ∈ Finset.Icc k n, (k.choose (i - k) : ℤ)
        + ((2 * k).choose k : ℤ) * (k.choose (n + 1 - k) : ℤ) := by
    intro k hk
    have hk' : k < n + 1 := Finset.mem_range.mp hk
    rw [Finset.sum_Icc_succ_top (by omega)]
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib]
  simp
  ring

end OMA.P821

theorem OMA.solution : type_of% @OMA.S_oeis_a103821.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 3 := ⟨n - 3, by omega⟩
  have h := OMA.P821.d_rec N
  have s3 := OMA.P821.a_succ (N + 2)
  have s2 := OMA.P821.a_succ (N + 1)
  have s1 := OMA.P821.a_succ N
  have e1 : N + 3 - 1 = N + 2 := by omega
  have e2 : N + 3 - 2 = N + 1 := by omega
  have e3 : N + 3 - 3 = N := by omega
  rw [e1, e2, e3]
  simp only [show N + 2 + 1 = N + 3 from rfl, show N + 1 + 1 = N + 2 from rfl] at s3 s2
  push_cast
  linear_combination h + ((N : ℤ) + 3) * s3 - (4 * (N : ℤ) + 10) * s2 - (4 * (N : ℤ) + 8) * s1

