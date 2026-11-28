import Mathlib

/-!
# A025180: a(n) = number of (s(0), s(1), ..., s(n)) such that s(i) is an integer, s(0) = 0, |s(1)| = 1, |s(i) - s(i-1)| <= 1 for i >= 2, s(n) = 2. Also a(n) = T(n,n-2), where T is the array defined in A025177.

Source: https://oeis.org/A025180
Credit: @vivanpoddar

The sequence (offset 2) begins 1, 2, 7, 20, 60, 176, 518, 1520, 4461, 13090, ...

The conjecture (R. J. Mathar, Feb 25 2015) reads
  Conjecture: -(n+2)*(n-3)*a(n) +2*(2*n+1)*(n-3)*a(n-1) +(-n^2+10*n-18)*a(n-2)
  -3*(2*n-3)*(n-3)*a(n-3)=0.
It is stated here for every n >= 5, the values of n for which all four terms are terms of the sequence
(the offset being 2). Check at n = 5: - 14*20 + 44*7 + 7*2 - 42*1 = 0.

Formalization. A sequence (s(0), ..., s(n)) of the kind counted is determined by its steps
s(i) - s(i-1); the first step is +1 or -1 (generating polynomial x + 1/x) and each of the n - 1 later
steps is -1, 0 or +1 (generating polynomial 1/x + 1 + x). Hence the number of such sequences with
s(n) = h is the coefficient of x^h in (x + 1/x)*(1/x + 1 + x)^(n-1), that is the coefficient of
x^(n+h) in (1 + x^2)*(1 + x + x^2)^(n-1) (equivalently T(n,n-h) for the array T of A025177, whose
n-th row lists the coefficients of this polynomial).
-/

namespace OMA.S_oeis_a025180

open Polynomial

/-- A025180: the coefficient of x^(n+2) in (1 + x^2)*(1 + x + x^2)^(n-1), for n ≥ 1. -/
noncomputable def a (n : ℕ) : ℤ := ((1 + X ^ 2 : ℤ[X]) * (1 + X + X ^ 2) ^ (n - 1)).coeff (n + 2)

/-- Mathar's conjectured recurrence for A025180, for n ≥ 5. -/
theorem main : ∀ n : ℕ, 5 ≤ n →
    -((n : ℤ) + 2) * ((n : ℤ) - 3) * a n + 2 * (2 * (n : ℤ) + 1) * ((n : ℤ) - 3) * a (n - 1)
      + (-(n : ℤ) ^ 2 + 10 * (n : ℤ) - 18) * a (n - 2)
      - 3 * (2 * (n : ℤ) - 3) * ((n : ℤ) - 3) * a (n - 3) = 0 := by
  sorry

end OMA.S_oeis_a025180
