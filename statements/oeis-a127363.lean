import Mathlib

/-!
# A127363: a(n) = Sum_{k=0..n} C(n,floor(k/2))*(-4)^(n-k).

Source: https://oeis.org/A127363
Credit: @vivanpoddar

The sequence (offset 0) begins 1, -3, 14, -57, 246, -1038, 4424, -18777, 79846, ...; the entry gives
the generating function
  G.f.: (1/sqrt(1-4x^2))(1+x*c(x^2))/(1+4*x*c(x^2)),
where c is the generating function of the Catalan numbers.

The conjecture (R. J. Mathar, Nov 24 2012) reads
  Conjecture: 4*n*a(n) +(17*n-8)*a(n-1) +2*(-8*n-1)*a(n-2) +68*(-n+2)*a(n-3)=0.
It is stated here for every n >= 3, the values of n for which all four terms are terms of the sequence.
Check at n = 3: 12*(-57) + 43*14 - 50*(-3) - 68*1 = 0; at n = 4: 16*246 + 60*(-57) - 66*14 - 136*(-3) = 0.

Formalization. S is the formal power series over the rationals with S^2 = 1 - 4*X^2 and constant term 1
(the constant term selects the branch of the square root), so that x*c(x^2) = (1 - S)/(2*X). Then
1 + x*c(x^2) = (2*X + 1 - S)/(2*X) and 1 + 4*x*c(x^2) = (X + 2 - 2*S)/X, and the generating function is
G = (2*X + 1 - S)/(2*S*(X + 2 - 2*S)). It is characterized by the relation obtained by clearing the
denominator, 2*S*(X + 2 - 2*S)*G = 2*X + 1 - S; the factor 2*S*(X + 2 - 2*S) is a nonzero power series
(it equals 2*X*S*(1 + 4*x*c(x^2))), so G is determined by this relation. a(n) is the coefficient of X^n
in G.
-/

namespace OMA.S_oeis_a127363

open PowerSeries

/-- Mathar's conjectured recurrence for A127363, for n ≥ 3. -/
theorem main : ∀ S G : ℚ⟦X⟧, S ^ 2 = 1 - 4 * X ^ 2 →
    coeff 0 S = 1 →
    2 * S * (X + 2 - 2 * S) * G = 2 * X + 1 - S →
    ∀ n : ℕ, 3 ≤ n →
      4 * (n : ℚ) * coeff n G + (17 * (n : ℚ) - 8) * coeff (n - 1) G
        + 2 * (-8 * (n : ℚ) - 1) * coeff (n - 2) G + 68 * (-(n : ℚ) + 2) * coeff (n - 3) G = 0 := by
  sorry

end OMA.S_oeis_a127363
