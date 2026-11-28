import Mathlib

/-!
# A108630: Expansion of g.f.: (1+x-sqrt(1-2*x-7*x^2-8*x^3-4*x^4))/(2*(1+x+x^2)).

Source: https://oeis.org/A108630
Credit: @vivanpoddar

The sequence (offset 1) begins 1, 1, 2, 6, 17, 54, 178, 606, 2116, 7533, 27242, 99799, ...;
a(n) is the coefficient of x^n in the generating function of the name.

The conjecture (R. J. Mathar, Sep 27 2014) reads
  Conjecture D-finite with recurrence: (n-1)*a(n) = (n-4)*a(n-1) +8*(n-4)*a(n-2) +(17*n-77)*a(n-3)
  +(19*n-100)*a(n-4) +12*(n-6)*a(n-5) +4*(n-7)*a(n-6).
As printed, with the offset 1 of the entry, this relation fails: at n = 7 the left-hand side is
6*178 = 1068 and the right-hand side is 3*54 + 24*17 + 42*6 + 33*2 + 12*1 + 0 = 900. The relation is
satisfied after shifting the index by one, that is with a(n) replaced by a(n-1) throughout (the form it
takes for the same numbers listed with offset 2):
  n*a(n) = (n-3)*a(n-1) + 8*(n-3)*a(n-2) + (17*n-60)*a(n-3) + (19*n-81)*a(n-4) + 12*(n-5)*a(n-5)
  + 4*(n-6)*a(n-6).
This corrected form is stated here, for n >= 7 (it involves a(n-6) and the offset is 1).

Formalization. S is the formal power series over the rationals with S^2 = 1 - 2*X - 7*X^2 - 8*X^3 - 4*X^4
and constant term 1 (the constant term selects the branch of the square root). The generating function G
is characterized by the relation obtained by clearing the denominator, 2*(1 + X + X^2)*G = 1 + X - S; the
factor 2*(1 + X + X^2) has constant term 2, so G is determined by this relation. a(n) is the coefficient
of X^n in G.
-/

namespace OMA.S_oeis_a108630

open PowerSeries

/-- Mathar's conjectured recurrence for the coefficients of the g.f. of A108630, with the index shift
that makes it hold, for n ≥ 7. -/
theorem main : ∀ S G : ℚ⟦X⟧, S ^ 2 = 1 - 2 * X - 7 * X ^ 2 - 8 * X ^ 3 - 4 * X ^ 4 →
    coeff 0 S = 1 →
    2 * (1 + X + X ^ 2) * G = 1 + X - S →
    ∀ n : ℕ, 7 ≤ n →
      (n : ℚ) * coeff n G - ((n : ℚ) - 3) * coeff (n - 1) G - 8 * ((n : ℚ) - 3) * coeff (n - 2) G
        - (17 * (n : ℚ) - 60) * coeff (n - 3) G - (19 * (n : ℚ) - 81) * coeff (n - 4) G
        - 12 * ((n : ℚ) - 5) * coeff (n - 5) G - 4 * ((n : ℚ) - 6) * coeff (n - 6) G = 0 := by
  sorry

end OMA.S_oeis_a108630
