import Mathlib

/-!
# A026135: Number of (s(0),s(1),...,s(n)) such that every s(i) is a nonnegative integer, s(0) = 1, |s(1) - s(0)| = 1, |s(i) - s(i-1)| <= 1 for i >= 2. Also sum of numbers in row n+1 of the array T defined in A026120.

Source: https://oeis.org/A026135
Credit: @vivanpoddar

The sequence (offset 0) begins 1, 2, 5, 14, 39, 110, 312, 890, 2550, 7334, 21161, ...; the entry gives
the generating function
  G.f.: ((x-1)^2*((1+x)/(1-3x))^(1/2) + x^2 - 1)/(2*x^2). - David Callan, Aug 16 2006

The conjecture (R. J. Mathar, Jun 23 2013) reads
  Conjecture: (n+2)*a(n) +3*(-n-1)*a(n-1) +(-n-2)*a(n-2) +3*(n-3)*a(n-3)=0.
It is stated here for every n >= 3, the values of n for which all four terms are terms of the sequence.
Check at n = 3: 5*14 - 12*5 - 5*2 + 0*1 = 0; at n = 4: 6*39 - 15*14 - 6*5 + 3*2 = 0.

Formalization. S is the formal power series over the rationals with S^2 = (1 + X)*(1 - 3*X) and
constant term 1 (the constant term selects the branch of the square root), so that
((1+x)/(1-3x))^(1/2) = S/(1 - 3*X). The generating function G is characterized by the relation obtained
by clearing the denominators, 2*X^2*(1 - 3*X)*G = (X - 1)^2*S + (X^2 - 1)*(1 - 3*X); multiplication by
X^2*(1 - 3*X) is injective on power series, so G is determined by this relation. a(n) is the
coefficient of X^n in G.
-/

namespace OMA.S_oeis_a026135

open PowerSeries

/-- Mathar's conjectured recurrence for A026135, for n ≥ 3. -/
theorem main : ∀ S G : ℚ⟦X⟧, S ^ 2 = (1 + X) * (1 - 3 * X) →
    coeff 0 S = 1 →
    2 * X ^ 2 * (1 - 3 * X) * G = (X - 1) ^ 2 * S + (X ^ 2 - 1) * (1 - 3 * X) →
    ∀ n : ℕ, 3 ≤ n →
      ((n : ℚ) + 2) * coeff n G + 3 * (-(n : ℚ) - 1) * coeff (n - 1) G
        + (-(n : ℚ) - 2) * coeff (n - 2) G + 3 * ((n : ℚ) - 3) * coeff (n - 3) G = 0 := by
  sorry

end OMA.S_oeis_a026135
