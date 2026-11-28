import Mathlib

/-!
# A243022: Expansion of -(2*x)/(1-sqrt(1-(2*(1-sqrt(1-4*x^2)))/x)).

Source: https://oeis.org/A243022
Credit: @vivanpoddar

The sequence (offset 0) begins -1, 1, 2, 2, 7, 18, 61, 198, 694, 2446, 8873, 32556, ...;
a(n) is the coefficient of x^n in the generating function of the name.

The conjecture (R. J. Mathar, Jul 15 2017) reads
  Conjecture D-finite with recurrence: +2*n*(n-1)*(2*n-3)*(5*n-12)*a(n)
  -(n-1)*(85*n^3-459*n^2+776*n-400)*a(n-1) +4*(-40*n^4+396*n^3-1455*n^2+2324*n-1360)*a(n-2)
  +4*(n-4)*(170*n^3-1258*n^2+3003*n-2185)*a(n-3) +16*(n-4)*(n-5)*(20*n^2-118*n+143)*a(n-4)
  -272*(n-4)*(n-5)*(n-6)*(5*n-7)*a(n-5)=0
It involves a(n-5) and the offset is 0, so it is stated for n >= 5 (the polynomial coefficients are
written out in expanded form below).

Formalization. T is the formal power series over the rationals with T^2 = 1 - 4*X^2 and constant term 1, that is
T = sqrt(1 - 4x^2); W is the formal power series with constant term 1 and X*W^2 = X - 2 + 2*T, that is
W = sqrt(1 - 2*(1 - sqrt(1 - 4x^2))/x) (the constant terms select the branches of the square roots; the
relation for W is the defining one with the denominator x cleared). The generating function
G = -(2x)/(1 - W) is characterized by G*(1 - W) = -(2*X); here 1 - W = 2*X + ... is a nonzero power
series, so G is determined by this relation.
a(n) is the coefficient of X^n in G.
-/

namespace OMA.S_oeis_a243022

open PowerSeries

/-- Mathar's conjectured recurrence for the coefficients of the g.f. of A243022, for n ≥ 5. -/
theorem main : ∀ T W G : ℚ⟦X⟧, T ^ 2 = 1 - 4 * X ^ 2 →
    coeff 0 T = 1 →
    X * W ^ 2 = X - 2 + 2 * T →
    coeff 0 W = 1 →
    G * (1 - W) = -(2 * X) →
    ∀ n : ℕ, 5 ≤ n →
      (20 * (n : ℚ) ^ 4 - 98 * (n : ℚ) ^ 3 + 150 * (n : ℚ) ^ 2 - 72 * (n : ℚ)) * coeff n G
        + (-85 * (n : ℚ) ^ 4 + 544 * (n : ℚ) ^ 3 - 1235 * (n : ℚ) ^ 2 + 1176 * (n : ℚ) - 400) * coeff (n - 1) G
        + (-160 * (n : ℚ) ^ 4 + 1584 * (n : ℚ) ^ 3 - 5820 * (n : ℚ) ^ 2 + 9296 * (n : ℚ) - 5440) * coeff (n - 2) G
        + (680 * (n : ℚ) ^ 4 - 7752 * (n : ℚ) ^ 3 + 32140 * (n : ℚ) ^ 2 - 56788 * (n : ℚ) + 34960) * coeff (n - 3) G
        + (320 * (n : ℚ) ^ 4 - 4768 * (n : ℚ) ^ 3 + 25680 * (n : ℚ) ^ 2 - 58352 * (n : ℚ) + 45760) * coeff (n - 4) G
        + (-1360 * (n : ℚ) ^ 4 + 22304 * (n : ℚ) ^ 3 - 129200 * (n : ℚ) ^ 2 + 304096 * (n : ℚ) - 228480) * coeff (n - 5) G = 0 := by
  sorry

end OMA.S_oeis_a243022
