import Mathlib

/-!
# A276310: G.f. A(x) satisfies: x = A(x)-2*A(x)^2-2*A(x)^3.

Source: https://oeis.org/A276310
Credit: @vivanpoddar

The sequence (offset 1) begins 1, 2, 10, 60, 404, 2912, 21984, 171600, 1373680, ...; a(n) is the
coefficient of x^n in the generating function A(x), the power series with zero constant term that
satisfies x = A(x) - 2*A(x)^2 - 2*A(x)^3 (the series reversion of x - 2*x^2 - 2*x^3).

The conjecture (R. J. Mathar, Sep 17 2016) reads
  Conjecture: 3*n*(n-1)*a(n) -13*(n-1)*(2*n-3)*a(n-1) -3*(3*n-5)*(3*n-7)*a(n-2)=0.
It is stated here for n >= 3, the values of n for which a(n), a(n-1) and a(n-2) are terms of the
sequence (the offset is 1). Check at n = 3: 18*10 - 78*2 - 24*1 = 0.

Formalization. G ranges over the formal power series over the rationals with constant term 0 that
satisfy G - 2*G^2 - 2*G^3 = X. These two conditions determine G (its coefficients are obtained
recursively from the equation), and a(n) is the coefficient of X^n in G.
-/

namespace OMA.S_oeis_a276310

open PowerSeries

/-- Mathar's conjectured recurrence for the coefficients of the g.f. of A276310, for n ≥ 3. -/
theorem main : ∀ G : ℚ⟦X⟧, coeff 0 G = 0 →
    G - 2 * G ^ 2 - 2 * G ^ 3 = X →
    ∀ n : ℕ, 3 ≤ n →
      3 * (n : ℚ) * ((n : ℚ) - 1) * coeff n G
        - 13 * ((n : ℚ) - 1) * (2 * (n : ℚ) - 3) * coeff (n - 1) G
        - 3 * (3 * (n : ℚ) - 5) * (3 * (n : ℚ) - 7) * coeff (n - 2) G = 0 := by
  sorry

end OMA.S_oeis_a276310
