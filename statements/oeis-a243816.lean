import Mathlib

/-!
# A243816: Expansion of (x*sqrt(4*x^2+1)-x)/(x*sqrt(-(2*sqrt(4*x^2+1)-x-2)/x) + sqrt(4*x^2+1)-x-1).

Source: https://oeis.org/A243816
Credit: @vivanpoddar

The sequence (offset 0) begins -1, 2, 0, 2, 5, 10, 27, 86, 264, 806, 2559, 8332, ...;
a(n) is the coefficient of x^n in the generating function of the name.

The conjecture (R. J. Mathar, Jan 25 2020) reads
  Conjecture D-finite with recurrence: 2*n*(n-1)*(2*n-3)*a(n) -(n-1)*(47*n^2-221*n+260)*a(n-1)
  +4*(38*n^3-300*n^2+777*n-660)*a(n-2) +4*(-94*n^3+1006*n^2-3617*n+4355)*a(n-3)
  +16*(n-5)*(64*n^2-510*n+1041)*a(n-4) -16*(n-5)*(n-6)*(47*n-221)*a(n-5)
  +1920*(n-5)*(n-6)*(n-7)*a(n-6)=0
It involves a(n-6) and the offset is 0, so it is stated for n >= 6 (the polynomial coefficients are
written out in expanded form below).

Formalization. T is the formal power series over the rationals with T^2 = 1 + 4*X^2 and constant term 1, that is
T = sqrt(4x^2 + 1); W is the formal power series with constant term 1 and X*W^2 = X + 2 - 2*T, that is
W = sqrt(-(2*sqrt(4x^2+1) - x - 2)/x) (the constant terms select the branches of the square roots; the
relation for W is the defining one with the denominator x cleared). The generating function
G = (x*T - x)/(x*W + T - x - 1) is characterized by G*(X*W + T - X - 1) = X*T - X; the factor
X*W + T - X - 1 = 4*X^2 + ... is a nonzero power series, so G is determined by this relation.
a(n) is the coefficient of X^n in G.
-/

namespace OMA.S_oeis_a243816

open PowerSeries

/-- Mathar's conjectured recurrence for the coefficients of the g.f. of A243816, for n ≥ 6. -/
theorem main : ∀ T W G : ℚ⟦X⟧, T ^ 2 = 1 + 4 * X ^ 2 →
    coeff 0 T = 1 →
    X * W ^ 2 = X + 2 - 2 * T →
    coeff 0 W = 1 →
    G * (X * W + T - X - 1) = X * T - X →
    ∀ n : ℕ, 6 ≤ n →
      (4 * (n : ℚ) ^ 3 - 10 * (n : ℚ) ^ 2 + 6 * (n : ℚ)) * coeff n G
        + (-47 * (n : ℚ) ^ 3 + 268 * (n : ℚ) ^ 2 - 481 * (n : ℚ) + 260) * coeff (n - 1) G
        + (152 * (n : ℚ) ^ 3 - 1200 * (n : ℚ) ^ 2 + 3108 * (n : ℚ) - 2640) * coeff (n - 2) G
        + (-376 * (n : ℚ) ^ 3 + 4024 * (n : ℚ) ^ 2 - 14468 * (n : ℚ) + 17420) * coeff (n - 3) G
        + (1024 * (n : ℚ) ^ 3 - 13280 * (n : ℚ) ^ 2 + 57456 * (n : ℚ) - 83280) * coeff (n - 4) G
        + (-752 * (n : ℚ) ^ 3 + 11808 * (n : ℚ) ^ 2 - 61456 * (n : ℚ) + 106080) * coeff (n - 5) G
        + (1920 * (n : ℚ) ^ 3 - 34560 * (n : ℚ) ^ 2 + 205440 * (n : ℚ) - 403200) * coeff (n - 6) G = 0 := by
  sorry

end OMA.S_oeis_a243816
