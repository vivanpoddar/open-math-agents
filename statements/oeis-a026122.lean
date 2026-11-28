import Mathlib

/-!
# A026122: a(n) is the number of (s(0),s(1),...,s(n)) such that every s(i) is a nonnegative integer, s(0) = 1, s(n) = 1, |s(1) - s(0)| = 1, |s(i) - s(i-1)| <= 1 for i >= 2. Also a(n) = T(n,n), where T is the array in A026120.

Source: https://oeis.org/A026122
Credit: @vivanpoddar

The sequence (offset 2) begins 2, 4, 11, 28, 74, 196, 525, 1416, 3846, 10508, ...; the entry gives the
generating function
  G.f.: (-1 + (1-z)^2 * M^2), with M the g.f. of the Motzkin numbers (A001006).
The coefficient of z^n in this series is a(n) for every n >= 2 (its coefficients of z^0 and z^1 vanish).

The conjecture (R. J. Mathar, Jun 23 2013) reads
  Conjecture: (n+4)*a(n) +(-3*n-5)*a(n-1) +(-n-6)*a(n-2) +3*(n-3)*a(n-3)=0.
It is stated here for every n >= 5, the values of n for which all four terms are terms of the sequence
(the offset being 2). Check at n = 5: 9*28 - 20*11 - 11*4 + 6*2 = 0; at n = 6:
10*74 - 23*28 - 12*11 + 9*4 = 0.

Formalization. S is the formal power series over the rationals with S^2 = 1 - 2*X - 3*X^2 and constant
term 1 (the constant term selects the branch of the square root), so that the Motzkin generating
function is M = (1 - X - S)/(2*X^2). The generating function G = -1 + (1 - X)^2*M^2 is characterized by
the relation obtained by clearing the denominator, 4*X^4*(G + 1) = (1 - X)^2*(1 - X - S)^2
(multiplication by X^4 is injective on power series). a(n) is the coefficient of X^n in G.
-/

namespace OMA.S_oeis_a026122

open PowerSeries

/-- Mathar's conjectured recurrence for A026122, for n ≥ 5. -/
theorem main : ∀ S G : ℚ⟦X⟧, S ^ 2 = 1 - 2 * X - 3 * X ^ 2 →
    coeff 0 S = 1 →
    4 * X ^ 4 * (G + 1) = (1 - X) ^ 2 * (1 - X - S) ^ 2 →
    ∀ n : ℕ, 5 ≤ n →
      ((n : ℚ) + 4) * coeff n G + (-3 * (n : ℚ) - 5) * coeff (n - 1) G
        + (-(n : ℚ) - 6) * coeff (n - 2) G + 3 * ((n : ℚ) - 3) * coeff (n - 3) G = 0 := by
  sorry

end OMA.S_oeis_a026122
