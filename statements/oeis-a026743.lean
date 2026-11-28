import Mathlib

/-!
# A026743: a(n) = Sum_{j=0..n} T(n,j), T given by A026736.

Source: https://oeis.org/A026743
Credit: @vivanpoddar

The sequence (offset 0) begins 1, 2, 4, 8, 17, 34, 73, 146, 314, 628, 1350, 2700, 5798, ...; the entry
gives the generating function
  G.f.: ((1-3*x^2)*sqrt((1+2*x)/(1-2*x)) + (1+2*x)*(1+x^2))/(2*(1 -4*x^2 - x^4)). - David Callan,
  Jan 17 2016

The conjecture (R. J. Mathar, Jan 13 2023) reads
  Conjecture D-finite with recurrence n*a(n) -2*a(n-1) +(-11*n+20)*a(n-2) +14*a(n-3) +(39*n-152)*a(n-4)
  -22*a(n-5) +(-41*n+268)*a(n-6) -6*a(n-7) +12*(-n+6)*a(n-8)=0.
It is stated here for every n >= 8, the values of n for which all nine terms are terms of the sequence.
Check at n = 8: 8*314 - 2*146 - 68*73 + 14*34 + 160*17 - 22*8 + (-60)*4 - 6*2 - 24*1 = 0.

Formalization. S is the formal power series over the rationals with S^2 = (1 + 2*X)*(1 - 2*X) and
constant term 1 (the constant term selects the branch of the square root), so that
sqrt((1+2*x)/(1-2*x)) = S/(1 - 2*X). The generating function G is characterized by the relation
obtained by clearing the denominators,
2*(1 - 4*X^2 - X^4)*(1 - 2*X)*G = (1 - 3*X^2)*S + (1 + 2*X)*(1 + X^2)*(1 - 2*X); the factor
2*(1 - 4*X^2 - X^4)*(1 - 2*X) has constant term 2, so G is determined by this relation. a(n) is the
coefficient of X^n in G.
-/

namespace OMA.S_oeis_a026743

open PowerSeries

/-- Mathar's conjectured recurrence for the row sums A026743, for n ≥ 8. -/
theorem main : ∀ S G : ℚ⟦X⟧, S ^ 2 = (1 + 2 * X) * (1 - 2 * X) →
    coeff 0 S = 1 →
    2 * (1 - 4 * X ^ 2 - X ^ 4) * (1 - 2 * X) * G = (1 - 3 * X ^ 2) * S + (1 + 2 * X) * (1 + X ^ 2) * (1 - 2 * X) →
    ∀ n : ℕ, 8 ≤ n →
      (n : ℚ) * coeff n G - 2 * coeff (n - 1) G + (-11 * (n : ℚ) + 20) * coeff (n - 2) G
        + 14 * coeff (n - 3) G + (39 * (n : ℚ) - 152) * coeff (n - 4) G - 22 * coeff (n - 5) G
        + (-41 * (n : ℚ) + 268) * coeff (n - 6) G - 6 * coeff (n - 7) G
        + 12 * (-(n : ℚ) + 6) * coeff (n - 8) G = 0 := by
  sorry

end OMA.S_oeis_a026743
