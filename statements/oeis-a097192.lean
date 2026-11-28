import Mathlib

/-!
# A097192: Main diagonal of triangle A097190, in which the n-th row polynomial R_n(y) is formed from
the initial (n+1) terms of g.f. A097191(y)^(n+1), where R_n(1/3) = 9^n for all n>=0.

Source: https://oeis.org/A097192
Credit: @vivanpoddar

The sequence (offset 0) begins 1, 24, 612, 15912, 417690, 11027016, 292215924, ...; the entry gives the
generating function
  G.f.: A(x) = 1/(1-27*x)^(8/9).

The conjecture (R. J. Mathar, Nov 16 2012) reads
  Conjecture: n*a(n) +3*(1-9*n)*a(n-1) = 0.
It is stated here for every n >= 1, the values of n for which a(n) and a(n-1) are terms of the sequence.
Check at n = 1: 24 - 24*1 = 0; at n = 2: 2*612 - 51*24 = 0.

Formalization. The generating function G = (1 - 27*X)^(-8/9) is characterized as the formal power
series over the rationals with G^9 * (1 - 27*X)^8 = 1: the constant term c of such a series satisfies
c^9 = 1, hence c = 1 over the rationals, and a power series with constant term 1 has exactly one ninth
root with constant term 1. a(n) is the coefficient of X^n in G.
-/

namespace OMA.S_oeis_a097192

open PowerSeries

/-- Mathar's conjectured recurrence for the coefficients of (1 - 27 x)^(-8/9) (A097192), for n ≥ 1. -/
theorem main : ∀ G : ℚ⟦X⟧, G ^ 9 * (1 - 27 * X) ^ 8 = 1 →
    ∀ n : ℕ, 1 ≤ n →
      (n : ℚ) * coeff n G + 3 * (1 - 9 * (n : ℚ)) * coeff (n - 1) G = 0 := by
  sorry

end OMA.S_oeis_a097192
