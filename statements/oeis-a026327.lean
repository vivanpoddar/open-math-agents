import Mathlib

/-!
# A026327: a(n) = number of (s(0), s(1), ..., s(n)) such that s(i) is a nonnegative integer and |s(i) - s(i-1)| <= 1 for i = 1,2,...,n, s(0) = 2, s(n) = 4. Also a(n) = T(n,n-2), where T is the array in A026323.

Source: https://oeis.org/A026327
Credit: @vivanpoddar

The sequence (offset 2) begins 1, 3, 10, 30, 90, 266, 783, 2295, 6710, 19580, 57057, 166101, ...; the
entry gives the generating function
  G.f: x^2*M(x)^2/(1-x-x^2*(M(x)+1/(1-x-x^2/(1-x)))), where M(x) is g.f. of Motzkin paths.
  - José Luis Ramírez Ramírez, Apr 20 2015

The conjecture (R. J. Mathar, Jun 23 2013) reads
  Conjecture: -(n+8)*(n-2)*a(n) +3*(2*n^2+7*n-28)*a(n-1) +3*(-3*n^2-n+36)*a(n-2) -4*(n+4)*(n-1)*a(n-3)
  +12*(n-1)*(n-2)*a(n-4)=0.
It is stated here for every n >= 6. These are the values of n for which all 5 terms involved are terms
of the sequence.
Check at n = 6: - 56*90 + 258*30 - 234*10 - 200*3 + 240*1 = 0.

Formalization. S is the formal power series over the rationals with S^2 = 1 - 2*X - 3*X^2 and constant
term 1 (the constant term selects the branch of the square root), so that the Motzkin generating
function is M = (1 - x - S)/(2*x^2). Since 1/(1-x-x^2/(1-x)) = (1 - x)/(1 - 2*x) and
x^2*M = (1 - x - S)/2, the denominator of the generating function equals
(1 - x + S)/2 - x^2*(1 - x)/(1 - 2*x), and multiplying G*(denominator) = (1 - x - S)^2/(4*x^2) by
4*x^2*(1 - 2*x) gives
(2*x^2*(1 - 2*x)*(1 - x + S) - 4*x^4*(1 - x))*G = (1 - 2*x)*(1 - x - S)^2. G is characterized by this
relation (the factor on the left is a nonzero power series, and multiplication by a nonzero power
series is injective). a(n) is the coefficient of X^n in G.
-/

namespace OMA.S_oeis_a026327

open PowerSeries

/-- The conjectured recurrence for A026327, for n ≥ 6. -/
theorem main : ∀ S G : ℚ⟦X⟧, S ^ 2 = 1 - 2 * X - 3 * X ^ 2 →
    coeff 0 S = 1 →
    (2 * X ^ 2 * (1 - 2 * X) * (1 - X + S) - 4 * X ^ 4 * (1 - X)) * G
      = (1 - 2 * X) * (1 - X - S) ^ 2 →
    ∀ n : ℕ, 6 ≤ n →
      -((n : ℚ) + 8) * ((n : ℚ) - 2) * coeff n G
        + 3 * (2 * (n : ℚ) ^ 2 + 7 * (n : ℚ) - 28) * coeff (n - 1) G
        + 3 * (-3 * (n : ℚ) ^ 2 - (n : ℚ) + 36) * coeff (n - 2) G
        - 4 * ((n : ℚ) + 4) * ((n : ℚ) - 1) * coeff (n - 3) G
        + 12 * ((n : ℚ) - 1) * ((n : ℚ) - 2) * coeff (n - 4) G = 0 := by
  sorry

end OMA.S_oeis_a026327
