import Mathlib

/-!
# A143020: Sum of the distances from a fixed node (root) to the next node in all non-crossing graphs on n nodes on a circle.

Source: https://oeis.org/A143020
Credit: @vivanpoddar

The sequence (offset 2) begins 1, 5, 31, 218, 1658, 13293, 110675, 947870, 8297926, 73924162,
668038006, 6108962580, ...; the entry gives the generating function
  G.f.: g(g-z)/z, where g=g(z), the g.f. for the number of non-crossing connected graphs on n nodes
  on a circle, satisfies g^3 + g^2 - 3zg + 2z^2 = 0 (A007297).

The conjecture (R. J. Mathar, May 10 2018) reads
  Conjecture: -(n-1) *(n+1) *(39*n^2-136*n+60) *a(n) +60 *(-18*n^2+57*n-7) *a(n-1) +12 *(3*n-7)
  *(3*n-8) *(39*n^2-58*n-37) *a(n-2)=0.
It is stated here for every n >= 4. These are the values of n for which all 3 terms involved are terms
of the sequence.
Check at n = 4: - 2100*31 - 4020*5 + 85200*1 = 0.

Formalization. T is the formal power series g of the entry: the solution of
T^3 + T^2 - 3*X*T + 2*X^2 = 0 with T = X + O(X^2) (the equation has three power series solutions, with
constant terms 0, 0 and -1; the two with constant term 0 have linear coefficients 1 and 2, and the
generating function x + x^2 + 4*x^3 + 23*x^4 + ... of A007297 is the one with linear coefficient 1).
The generating function G = g*(g - z)/z is characterized by X*G = T*(T - X) (multiplication by X is
injective on power series). a(n) is the coefficient of X^n in G.
-/

namespace OMA.S_oeis_a143020

open PowerSeries

/-- The conjectured recurrence for A143020, for n ≥ 4. -/
theorem main : ∀ T G : ℚ⟦X⟧, T ^ 3 + T ^ 2 - 3 * X * T + 2 * X ^ 2 = 0 →
    coeff 0 T = 0 →
    coeff 1 T = 1 →
    X * G = T * (T - X) →
    ∀ n : ℕ, 4 ≤ n →
      -((n : ℚ) - 1) * ((n : ℚ) + 1) * (39 * (n : ℚ) ^ 2 - 136 * (n : ℚ) + 60) * coeff n G
        + 60 * (-18 * (n : ℚ) ^ 2 + 57 * (n : ℚ) - 7) * coeff (n - 1) G
        + 12 * (3 * (n : ℚ) - 7) * (3 * (n : ℚ) - 8) * (39 * (n : ℚ) ^ 2 - 58 * (n : ℚ) - 37) * coeff (n - 2) G = 0 := by
  sorry

end OMA.S_oeis_a143020
