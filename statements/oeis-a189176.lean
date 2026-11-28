import Mathlib

/-!
# A189176: Row sums of the Riordan matrix (1+x/sqrt(1-4*x),(1-sqrt(1-4*x))/2) (A189175).

Source: https://oeis.org/A189176
Credit: @vivanpoddar

The sequence (offset 0) begins 1, 2, 5, 15, 49, 168, 594, 2145, 7865, 29172, 109174, ...; the entry
gives the generating function
  G.f.: (1-5*x+4*x^2-(1-5*x)*sqrt(1-4x))/(2*x*(1-4*x)).

The conjecture (R. J. Mathar, Nov 15 2011) reads
  Conjecture: (n+1)*a(n) + 3*(1-3*n)*a(n-1) + 10*(2*n-3)*a(n-2) = 0.
At n = 2 the relation fails: 3*5 - 15*2 + 10*1 = -5. It holds from n = 3 on
(n = 3: 4*15 - 24*5 + 30*2 = 0; n = 4: 5*49 - 33*15 + 50*5 = 0), and it is stated here for n >= 3.

Formalization. S is the formal power series over the rationals with S^2 = 1 - 4*X and constant term 1
(the constant term selects the branch of the square root). The generating function G is characterized
by the relation obtained by clearing the denominator,
2*X*(1 - 4*X)*G = 1 - 5*X + 4*X^2 - (1 - 5*X)*S; multiplication by X*(1 - 4*X) is injective on power
series, so G is determined by this relation. a(n) is the coefficient of X^n in G.
-/

namespace OMA.S_oeis_a189176

open PowerSeries

/-- Mathar's conjectured recurrence for the row sums A189176, for n ≥ 3. -/
theorem main : ∀ S G : ℚ⟦X⟧, S ^ 2 = 1 - 4 * X →
    coeff 0 S = 1 →
    2 * X * (1 - 4 * X) * G = 1 - 5 * X + 4 * X ^ 2 - (1 - 5 * X) * S →
    ∀ n : ℕ, 3 ≤ n →
      ((n : ℚ) + 1) * coeff n G + 3 * (1 - 3 * (n : ℚ)) * coeff (n - 1) G
        + 10 * (2 * (n : ℚ) - 3) * coeff (n - 2) G = 0 := by
  sorry

end OMA.S_oeis_a189176
