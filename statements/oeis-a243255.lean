import Mathlib

/-!
# A243255: Expansion of 1/2 - (1/2)*(sqrt((2*sqrt(-3*x^2 - 2*x + 1) + 3*x - 2)/x)).

Source: https://oeis.org/A243255
Credit: @vivanpoddar

The sequence (offset 0) begins 0, 1, 2, 6, 20, 73, 283, 1149, 4833, 20901, 92406, 415878, ...;
a(n) is the coefficient of x^n in the generating function of the name.

The conjecture (R. J. Mathar, Jul 15 2017) reads
  Conjecture D-finite with recurrence: 2*n*(2*n+1)*a(n) + (-65*n^2+119*n-42)*a(n-1) +
  3*(97*n^2-373*n+342)*a(n-2) - 9*(23*n-68)*(n-3)*a(n-3) - 567*(n-3)*(n-4)*a(n-4) = 0
It involves a(n-4) and the offset is 0, so it is stated for n >= 4 (the polynomial coefficients are
written out in expanded form below).

Formalization. T is the formal power series over the rationals with T^2 = 1 - 2*X - 3*X^2 and constant term 1, that is
T = sqrt(-3x^2 - 2x + 1); W is the formal power series with constant term 1 and X*W^2 = 2*T + 3*X - 2, that is
W = sqrt((2*sqrt(-3x^2-2x+1) + 3x - 2)/x) (the constant terms select the branches of the square roots; the
relation for W is the defining one with the denominator x cleared). The generating function
G = 1/2 - (1/2)*W is given by 2*G = 1 - W.
a(n) is the coefficient of X^n in G.
-/

namespace OMA.S_oeis_a243255

open PowerSeries

/-- Mathar's conjectured recurrence for the coefficients of the g.f. of A243255, for n ≥ 4. -/
theorem main : ∀ T W G : ℚ⟦X⟧, T ^ 2 = 1 - 2 * X - 3 * X ^ 2 →
    coeff 0 T = 1 →
    X * W ^ 2 = 2 * T + 3 * X - 2 →
    coeff 0 W = 1 →
    2 * G = 1 - W →
    ∀ n : ℕ, 4 ≤ n →
      (4 * (n : ℚ) ^ 2 + 2 * (n : ℚ)) * coeff n G
        + (-65 * (n : ℚ) ^ 2 + 119 * (n : ℚ) - 42) * coeff (n - 1) G
        + (291 * (n : ℚ) ^ 2 - 1119 * (n : ℚ) + 1026) * coeff (n - 2) G
        + (-207 * (n : ℚ) ^ 2 + 1233 * (n : ℚ) - 1836) * coeff (n - 3) G
        + (-567 * (n : ℚ) ^ 2 + 3969 * (n : ℚ) - 6804) * coeff (n - 4) G = 0 := by
  sorry

end OMA.S_oeis_a243255
