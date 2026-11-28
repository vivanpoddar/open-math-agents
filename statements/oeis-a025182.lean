import Mathlib

/-!
# A025182: a(n) = number of (s(0), s(1), ..., s(n)) such that s(i) is an integer, s(0) = 0, |s(1)| = 1, |s(i) - s(i-1)| <= 1 for i >= 2, s(n) = 4. Also a(n) = T(n,n-4), where T is the array defined in A025177.

Source: https://oeis.org/A025182
Credit: @vivanpoddar

The sequence (offset 4) begins 1, 4, 16, 56, 189, 616, 1968, 6192, 19272, 59488, ...

The entry contains two conjectures (R. J. Mathar, Feb 25 2015):
  Conjecture: -(n-4)*(n+4)*a(n) +(4*n^2-7*n-29)*a(n-1) +(-2*n^2+17*n-2)*a(n-2) -(4*n+1)*(n-3)*a(n-3)
  +3*(n-3)*(n-4)*a(n-4)=0.
  Conjecture: -(n-4)*(n+4)*(n^2-3*n+6)*a(n) +(n-1)*(2*n^3-5*n^2+11*n-36)*a(n-1)
  +3*(n-1)*(n-2)*(n^2-n+4)*a(n-2)=0.
Both are stated here, each for the values of n for which all terms involved are terms of the sequence
(the offset being 4): the first for n >= 8 and the second for n >= 6. Checks: the first at n = 8,
- 48*189 + 171*56 + 6*16 - 165*4 + 60*1 = 0; the second at n = 6,
- 480*16 + 1410*4 + 2040*1 = 0.

Formalization. A sequence (s(0), ..., s(n)) of the kind counted is determined by its steps
s(i) - s(i-1); the first step is +1 or -1 (generating polynomial x + 1/x) and each of the n - 1 later
steps is -1, 0 or +1 (generating polynomial 1/x + 1 + x). Hence the number of such sequences with
s(n) = h is the coefficient of x^h in (x + 1/x)*(1/x + 1 + x)^(n-1), that is the coefficient of
x^(n+h) in (1 + x^2)*(1 + x + x^2)^(n-1) (equivalently T(n,n-h) for the array T of A025177, whose
n-th row lists the coefficients of this polynomial).
-/

namespace OMA.S_oeis_a025182

open Polynomial

/-- A025182: the coefficient of x^(n+4) in (1 + x^2)*(1 + x + x^2)^(n-1), for n ≥ 1. -/
noncomputable def a (n : ℕ) : ℤ := ((1 + X ^ 2 : ℤ[X]) * (1 + X + X ^ 2) ^ (n - 1)).coeff (n + 4)

/-- Mathar's two conjectured recurrences for A025182: the one of order 4 for n ≥ 8 and the one of order 2 for n ≥ 6. -/
theorem main : (∀ n : ℕ, 8 ≤ n →
      -((n : ℤ) - 4) * ((n : ℤ) + 4) * a n + (4 * (n : ℤ) ^ 2 - 7 * (n : ℤ) - 29) * a (n - 1)
        + (-2 * (n : ℤ) ^ 2 + 17 * (n : ℤ) - 2) * a (n - 2)
        - (4 * (n : ℤ) + 1) * ((n : ℤ) - 3) * a (n - 3)
        + 3 * ((n : ℤ) - 3) * ((n : ℤ) - 4) * a (n - 4) = 0) ∧
    (∀ n : ℕ, 6 ≤ n →
      -((n : ℤ) - 4) * ((n : ℤ) + 4) * ((n : ℤ) ^ 2 - 3 * (n : ℤ) + 6) * a n
        + ((n : ℤ) - 1) * (2 * (n : ℤ) ^ 3 - 5 * (n : ℤ) ^ 2 + 11 * (n : ℤ) - 36) * a (n - 1)
        + 3 * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) ^ 2 - (n : ℤ) + 4) * a (n - 2) = 0) := by
  sorry

end OMA.S_oeis_a025182
