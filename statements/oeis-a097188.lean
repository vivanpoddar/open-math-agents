import Mathlib

/-!
# A097188: G.f. A(x) satisfies A057083(x*A(x)) = A(x) and so equals the ratio of the g.f.s of any two adjacent diagonals of triangle A097186.

Source: https://oeis.org/A097188
Credit: @vivanpoddar

The sequence (offset 0) begins 1, 3, 15, 90, 594, 4158, 30294, 227205, 1741905, ...; the entry gives the
closed form of its generating function,
  G.f.: A(x) = (1 - (1-9*x)^(1/3))/(3*x).

The conjecture (R. J. Mathar, Nov 16 2012) reads
  Conjecture: (n+1)*a(n) +3*(-3*n+1)*a(n-1)=0.
It is stated here for every n >= 1, the values of n for which a(n) and a(n-1) are terms of the sequence.
Check at n = 1: 2*3 - 6*1 = 0; at n = 2: 3*15 - 15*3 = 0.

Formalization. S is the formal power series over the rationals with S^3 = 1 - 9*X and constant term 1
(the constant term selects the cube root), and the generating function G is characterized by the
relation obtained by clearing the denominator, 3*X*G = 1 - S (multiplication by X is injective on
power series, so G is determined). a(n) is the coefficient of X^n in G.
-/

namespace OMA.S_oeis_a097188

open PowerSeries

/-- Mathar's conjectured recurrence for the coefficients of the g.f. of A097188, for n ≥ 1. -/
theorem main : ∀ S G : ℚ⟦X⟧, S ^ 3 = 1 - 9 * X →
    coeff 0 S = 1 →
    3 * X * G = 1 - S →
    ∀ n : ℕ, 1 ≤ n →
      ((n : ℚ) + 1) * coeff n G + 3 * (-3 * (n : ℚ) + 1) * coeff (n - 1) G = 0 := by
  sorry

end OMA.S_oeis_a097188
