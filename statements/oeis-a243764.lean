import Mathlib

/-!
# A243764: Expansion of -((2*sqrt(1-4*x)-2)*x)/(sqrt(8*x+4*sqrt(1-4*x)-3)-1).

Source: https://oeis.org/A243764
Credit: @vivanpoddar

The sequence (offset 0) begins -1, 1, 3, 4, 13, 36, 122, 408, 1453, 5236, 19374, 72616, ...;
a(n) is the coefficient of x^n in the generating function of the name.

The conjecture (R. J. Mathar, Jun 07 2016) reads
  Conjecture: 245*n*(n-1)*(n-2)*a(n) -140*(n-1)*(n-2)*(28*n-81)*a(n-1)
  +4*(n-2)*(5812*n^2-41488*n+72261)*a(n-2) +16*(-3368*n^3+45144*n^2-191968*n+260859)*a(n-3)
  +128*(-152*n^3-768*n^2+16748*n-45483)*a(n-4) +2048*(2*n-11)*(74*n^2-715*n+1629)*a(n-5)
  -98304*(n-7)*(2*n-11)*(2*n-13)*a(n-6)=0.
It involves a(n-6). At n = 6 the left-hand side equals 24576 for the terms of the entry, so the relation
fails there; it holds from n = 7 on, and it is stated here for n >= 7.

Formalization. T is the formal power series over the rationals with T^2 = 1 - 4*X and constant term 1; W is
the formal power series with W^2 = 8*X + 4*T - 3 and constant term 1, that is
W = sqrt(8x + 4*sqrt(1-4x) - 3) (the constant terms select the branches of the square roots). The
generating function G = -((2*T - 2)*X)/(W - 1) is characterized by G*(W - 1) = -((2*T - 2)*X); here
W - 1 = -4*X^2 - ... is a nonzero power series, so G is determined by this relation. Its constant term -1 is
recorded as an additional (redundant) hypothesis. a(n) is the coefficient of X^n in G.
-/

namespace OMA.S_oeis_a243764

open PowerSeries

/-- Mathar's conjectured recurrence for the coefficients of the g.f. of A243764, for n ≥ 7. -/
theorem main : ∀ T W G : ℚ⟦X⟧, T ^ 2 = 1 - 4 * X →
    coeff 0 T = 1 →
    W ^ 2 = 8 * X + 4 * T - 3 →
    coeff 0 W = 1 →
    G * (W - 1) = -((2 * T - 2) * X) →
    coeff 0 G = -1 →
    ∀ n : ℕ, 7 ≤ n →
      245 * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * coeff n G
        - 140 * ((n : ℚ) - 1) * ((n : ℚ) - 2) * (28 * (n : ℚ) - 81) * coeff (n - 1) G
        + 4 * ((n : ℚ) - 2) * (5812 * (n : ℚ) ^ 2 - 41488 * (n : ℚ) + 72261) * coeff (n - 2) G
        + 16 * (-3368 * (n : ℚ) ^ 3 + 45144 * (n : ℚ) ^ 2 - 191968 * (n : ℚ) + 260859) * coeff (n - 3) G
        + 128 * (-152 * (n : ℚ) ^ 3 - 768 * (n : ℚ) ^ 2 + 16748 * (n : ℚ) - 45483) * coeff (n - 4) G
        + 2048 * (2 * (n : ℚ) - 11) * (74 * (n : ℚ) ^ 2 - 715 * (n : ℚ) + 1629) * coeff (n - 5) G
        - 98304 * ((n : ℚ) - 7) * (2 * (n : ℚ) - 11) * (2 * (n : ℚ) - 13) * coeff (n - 6) G = 0 := by
  sorry

end OMA.S_oeis_a243764
