import Mathlib

/-!
# A273905: Number of symmetric bargraphs having semiperimeter n (n>=2).

Source: https://oeis.org/A273905
Credit: @vivanpoddar

The sequence (offset 2) begins 1, 2, 3, 5, 9, 15, 27, 46, 83, 143, 259, 450, 817, ...; the entry gives
the generating function
  G.f.: g(z)=(1+z)(z^4+2z^3+2z^2-1+Q)/(2z(1-z-z^2-z^3)), where
  Q = sqrt((1-z^2)(1-z-z^2-z^3)(1+z-z^2+z^3)).

The conjecture (R. J. Mathar, Jul 22 2022) reads
  Conjecture D-finite with recurrence (n+1)*a(n) +2*(-1)*a(n-1) +2*(-2*n+3)*a(n-2) +2*(n-6)*a(n-4)
  +6*(1)*a(n-5) -2*a(n-6) +(n-9)*a(n-8)=0.
It is stated here for every n >= 10, the values of n for which all terms involved (down to a(n-8), the
offset being 2) are terms of the sequence. Check at n = 10:
11*83 - 2*46 - 34*27 + 8*9 + 6*5 - 2*3 + 1*1 = 913 - 92 - 918 + 72 + 30 - 6 + 1 = 0.

Formalization. S is the formal power series over the rationals with
S^2 = (1 - X^2)*(1 - X - X^2 - X^3)*(1 + X - X^2 + X^3) and constant term 1 (the constant term selects
the branch of the square root Q). The generating function G is characterized by the relation obtained
by clearing the denominator, 2*X*(1 - X - X^2 - X^3)*G = (1 + X)*(X^4 + 2*X^3 + 2*X^2 - 1 + S);
multiplication by X*(1 - X - X^2 - X^3) is injective on power series, so G is determined by this
relation. a(n) is the coefficient of X^n in G.
-/

namespace OMA.S_oeis_a273905

open PowerSeries

/-- Mathar's conjectured recurrence for the number of symmetric bargraphs (A273905), for n ≥ 10. -/
theorem main : ∀ S G : ℚ⟦X⟧, S ^ 2 = (1 - X ^ 2) * (1 - X - X ^ 2 - X ^ 3) * (1 + X - X ^ 2 + X ^ 3) →
    coeff 0 S = 1 →
    2 * X * (1 - X - X ^ 2 - X ^ 3) * G = (1 + X) * (X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 - 1 + S) →
    ∀ n : ℕ, 10 ≤ n →
      ((n : ℚ) + 1) * coeff n G - 2 * coeff (n - 1) G + 2 * (-2 * (n : ℚ) + 3) * coeff (n - 2) G
        + 2 * ((n : ℚ) - 6) * coeff (n - 4) G + 6 * coeff (n - 5) G - 2 * coeff (n - 6) G
        + ((n : ℚ) - 9) * coeff (n - 8) G = 0 := by
  sorry

end OMA.S_oeis_a273905
