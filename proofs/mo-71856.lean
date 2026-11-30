import OMAStatements.S_mo_71856
import Mathlib

namespace OMA.P_mo_71856

theorem bernoulli'_six : bernoulli' 6 = 1 / 42 := by
  have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)
  have c1 : Nat.choose 6 1 = 6 := by decide
  have c2 : Nat.choose 6 2 = 15 := by decide
  have c3 : Nat.choose 6 3 = 20 := by decide
  have c4 : Nat.choose 6 4 = 15 := by decide
  have c5 : Nat.choose 6 5 = 6 := by decide
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, c1, c2, c3, c4, c5, h5]

theorem zeta_six : riemannZeta 6 = (Real.pi : ℂ) ^ 6 / 945 := by
  have h := riemannZeta_two_mul_nat (k := 3) (by norm_num)
  have e : (2 : ℂ) * ((3 : ℕ) : ℂ) = 6 := by norm_num
  rw [e] at h
  rw [h, bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_six]
  have f : Nat.factorial (2 * 3) = 720 := by decide
  rw [f]
  push_cast
  ring

theorem factor (p : Nat.Primes) :
    (1 - (p : ℂ) ^ (-(2 : ℂ)))⁻¹ * (1 - (p : ℂ) ^ (-(3 : ℂ)))⁻¹ / (1 - (p : ℂ) ^ (-(6 : ℂ)))⁻¹
      = 1 - 1 / ((p : ℂ) - (p : ℂ) ^ 2) := by
  have hp2 : 2 ≤ (p : ℕ) := p.2.two_le
  set x : ℂ := ((p : ℕ) : ℂ) with hx
  have e2 : (p : ℂ) ^ (-(2 : ℂ)) = (x ^ 2)⁻¹ := by
    rw [Complex.cpow_neg, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  have e3 : (p : ℂ) ^ (-(3 : ℂ)) = (x ^ 3)⁻¹ := by
    rw [Complex.cpow_neg, show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  have e6 : (p : ℂ) ^ (-(6 : ℂ)) = (x ^ 6)⁻¹ := by
    rw [Complex.cpow_neg, show (6 : ℂ) = ((6 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  rw [e2, e3, e6]
  have hx0 : x ≠ 0 := by rw [hx]; exact_mod_cast (by omega : (p : ℕ) ≠ 0)
  have hpow : ∀ k : ℕ, 0 < k → x ^ k ≠ 1 := by
    intro k hk h
    rw [hx] at h
    have : ((p : ℕ) ^ k : ℕ) = 1 := by exact_mod_cast h
    have : 2 ^ k ≤ (p : ℕ) ^ k := Nat.pow_le_pow_left hp2 k
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  have hA : x ^ 2 - 1 ≠ 0 := sub_ne_zero.2 (hpow 2 (by norm_num))
  have hB : x ^ 3 - 1 ≠ 0 := sub_ne_zero.2 (hpow 3 (by norm_num))
  have hC : x ^ 6 - 1 ≠ 0 := sub_ne_zero.2 (hpow 6 (by norm_num))
  have h1 : x - 1 ≠ 0 := by
    have := sub_ne_zero.2 (hpow 1 (by norm_num)); rwa [pow_one] at this
  have h1' : 1 - x ≠ 0 := by
    intro h; apply h1; linear_combination -h
  have hA' : 1 - x ^ 2 ≠ 0 := by
    intro h; apply hA; linear_combination -h
  have hB' : 1 - x ^ 3 ≠ 0 := by
    intro h; apply hB; linear_combination -h
  have hD : 1 - x ^ 2 - x ^ 3 + x ^ 5 ≠ 0 := by
    have : 1 - x ^ 2 - x ^ 3 + x ^ 5 = (1 - x ^ 2) * (1 - x ^ 3) := by ring
    rw [this]; exact mul_ne_zero hA' hB'
  have e2' : 1 - (x ^ 2)⁻¹ = (x ^ 2 - 1) / x ^ 2 := by field_simp
  have e3' : 1 - (x ^ 3)⁻¹ = (x ^ 3 - 1) / x ^ 3 := by field_simp
  have e6' : 1 - (x ^ 6)⁻¹ = (x ^ 6 - 1) / x ^ 6 := by field_simp
  have hxx : x - x ^ 2 = -(x * (x - 1)) := by ring
  rw [e2', e3', e6', hxx, inv_div, inv_div, inv_div]
  rw [div_eq_iff (div_ne_zero (pow_ne_zero _ hx0) hC)]
  field_simp
  ring

end OMA.P_mo_71856

open OMA.P_mo_71856

theorem OMA.solution : type_of% @OMA.S_mo_71856.main := by
  have hs2 := riemannZeta_eulerProduct_hasProd (s := 2) (by norm_num)
  have hs3 := riemannZeta_eulerProduct_hasProd (s := 3) (by norm_num)
  have hs6 := riemannZeta_eulerProduct_hasProd (s := 6) (by norm_num)
  have hz6 : riemannZeta 6 ≠ 0 := by
    rw [zeta_six]
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact div_ne_zero (pow_ne_zero _ this) (by norm_num)
  have h := (hs2.mul hs3).div₀ hs6 hz6
  have hfun : (fun p : Nat.Primes => (1 - (p : ℂ) ^ (-(2 : ℂ)))⁻¹ * (1 - (p : ℂ) ^ (-(3 : ℂ)))⁻¹
      / (1 - (p : ℂ) ^ (-(6 : ℂ)))⁻¹) = fun p : Nat.Primes => 1 - 1 / ((p : ℂ) - (p : ℂ) ^ 2) := by
    funext p; exact factor p
  rw [hfun] at h
  rw [h.tprod_eq, riemannZeta_two, zeta_six]
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring
