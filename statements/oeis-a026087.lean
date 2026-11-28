import Mathlib

/-!
# A026087: a(n) = number of (s(0), s(1), ..., s(n)) such that every s(i) is an integer, s(0) = 0, |s(i) - s(i-1)| = 1 for i = 1,2,3; |s(i) - s(i-1)| <= 1 for i >= 4, s(n) = 4. Also a(n) = T(n,n-4), where T is the array defined in A026082.

Source: https://oeis.org/A026087
Credit: @vivanpoddar

The sequence (offset 4) begins 1, 2, 9, 28, 93, 294, 925, 2872, 8856, 27136, ...

The conjecture (R. J. Mathar, Jun 23 2013) reads
  Conjecture: -(n-4)*(n+4)*a(n) +(4*n^2-11*n-27)*a(n-1) +(-2*n^2+29*n-24)*a(n-2)
  -(4*n+5)*(n-5)*a(n-3) +3*(n-5)*(n-6)*a(n-4)=0.
It is stated here for every n >= 8, the values of n for which all five terms are terms of the sequence
(the offset being 4). Check at n = 8: - 48*93 + 141*28 + 80*9 - 111*2 + 18*1 = 0.

Formalization. A sequence (s(0), ..., s(n)) of the kind counted is determined by its steps
s(i) - s(i-1); each of the first three steps is +1 or -1 (generating polynomial x + 1/x) and each of
the n - 3 later steps is -1, 0 or +1 (generating polynomial 1/x + 1 + x). Hence the number of such
sequences with s(n) = h is the coefficient of x^h in (x + 1/x)^3*(1/x + 1 + x)^(n-3), that is the
coefficient of x^(n+h) in (1 + x^2)^3*(1 + x + x^2)^(n-3).
-/

namespace OMA.S_oeis_a026087

open Polynomial

/-- A026087: the coefficient of x^(n+4) in (1 + x^2)^3*(1 + x + x^2)^(n-3), for n ≥ 3. -/
noncomputable def a (n : ℕ) : ℤ := ((1 + X ^ 2 : ℤ[X]) ^ 3 * (1 + X + X ^ 2) ^ (n - 3)).coeff (n + 4)

/-- Mathar's conjectured recurrence for A026087, for n ≥ 8. -/
theorem main : ∀ n : ℕ, 8 ≤ n →
    -((n : ℤ) - 4) * ((n : ℤ) + 4) * a n + (4 * (n : ℤ) ^ 2 - 11 * (n : ℤ) - 27) * a (n - 1)
      + (-2 * (n : ℤ) ^ 2 + 29 * (n : ℤ) - 24) * a (n - 2)
      - (4 * (n : ℤ) + 5) * ((n : ℤ) - 5) * a (n - 3)
      + 3 * ((n : ℤ) - 5) * ((n : ℤ) - 6) * a (n - 4) = 0 := by
  sorry

end OMA.S_oeis_a026087
