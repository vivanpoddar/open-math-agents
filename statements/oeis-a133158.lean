import Mathlib

/-!
# A133158: Binomial transform of A126568, second binomial transform of A026641.

Source: https://oeis.org/A133158
Credit: @vivanpoddar

The sequence (offset 0) begins 1, 3, 12, 57, 294, 1578, 8658, 48177, 270774, 1533450, ...

A026641 (1, 1, 4, 13, 46, 166, 610, ...) has the generating function 2/(3*sqrt(1-4*z)-1+4*z) (stated
in its entry). The binomial transform b(n) = Sum_{k} binomial(n,k)*a(k) of a sequence with generating
function A(x) has the generating function A(x/(1-x))/(1-x), and the second binomial transform
Sum_{k} binomial(n,k)*2^(n-k)*a(k) has the generating function A(x/(1-2*x))/(1-2*x). For A026641 this
gives, with 1 - 4*x/(1-2*x) = (1-6*x)/(1-2*x),
  G.f.: 2/(3*sqrt((1-2*x)*(1-6*x)) - 1 + 6*x),
whose expansion 1 + 3*x + 12*x^2 + 57*x^3 + 294*x^4 + ... reproduces the terms of the entry.

The conjecture (R. J. Mathar, Jun 30 2013) reads
  Conjecture: 2*n*a(n) + (-19*n+12)*a(n-1) + 6*(8*n-11)*a(n-2) + 36*(-n+2)*a(n-3) = 0.
It is stated here for every n >= 3, the values of n for which all four terms are terms of the sequence.
Check at n = 3: 6*57 - 45*12 + 78*3 - 36*1 = 0; at n = 4: 8*294 - 64*57 + 126*12 - 72*3 = 0.

Formalization. S is the formal power series over the rationals with S^2 = (1 - 2*X)*(1 - 6*X) and
constant term 1 (the constant term selects the branch of the square root). The generating function G
is characterized by the relation (3*S - 1 + 6*X)*G = 2; the factor 3*S - 1 + 6*X has constant term 2,
so G is determined by this relation. a(n) is the coefficient of X^n in G.
-/

namespace OMA.S_oeis_a133158

open PowerSeries

/-- Mathar's conjectured recurrence for A133158 (second binomial transform of A026641), for n ≥ 3. -/
theorem main : ∀ S G : ℚ⟦X⟧, S ^ 2 = (1 - 2 * X) * (1 - 6 * X) →
    coeff 0 S = 1 →
    (3 * S - 1 + 6 * X) * G = 2 →
    ∀ n : ℕ, 3 ≤ n →
      2 * (n : ℚ) * coeff n G + (-19 * (n : ℚ) + 12) * coeff (n - 1) G
        + 6 * (8 * (n : ℚ) - 11) * coeff (n - 2) G + 36 * (-(n : ℚ) + 2) * coeff (n - 3) G = 0 := by
  sorry

end OMA.S_oeis_a133158
