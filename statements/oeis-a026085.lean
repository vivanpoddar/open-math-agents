import Mathlib

/-!
# A026085: a(n) = number of (s(0), s(1), ..., s(n)) such that every s(i) is an integer, s(0) = 0, |s(i) - s(i-1)| = 1 for i = 1,2,3; |s(i) - s(i-1)| <= 1 for i >= 4, s(n) = 2. Also a(n) = T(n,n-2), where T is the array defined in A026082.

Source: https://oeis.org/A026085
Credit: @vivanpoddar

The sequence (offset 4) begins 4, 8, 27, 76, 226, 660, 1939, 5688, 16704, 49072, ...

The conjecture (R. J. Mathar, Jun 23 2013) reads
  Conjecture: (n+2)*a(n) +(-5*n-1)*a(n-1) +4*(n-4)*a(n-2) +8*(n-1)*a(n-3) +(-5*n+34)*a(n-4)
  +3*(-n+7)*a(n-5)=0.
It is stated here for every n >= 9, the values of n for which all six terms are terms of the sequence
(the offset being 4). Check at n = 9: 11*660 - 46*226 + 20*76 + 64*27 - 11*8 - 6*4 = 0.

Formalization. A sequence (s(0), ..., s(n)) of the kind counted is determined by its steps
s(i) - s(i-1); each of the first three steps is +1 or -1 (generating polynomial x + 1/x) and each of
the n - 3 later steps is -1, 0 or +1 (generating polynomial 1/x + 1 + x). Hence the number of such
sequences with s(n) = h is the coefficient of x^h in (x + 1/x)^3*(1/x + 1 + x)^(n-3), that is the
coefficient of x^(n+h) in (1 + x^2)^3*(1 + x + x^2)^(n-3).
-/

namespace OMA.S_oeis_a026085

open Polynomial

/-- A026085: the coefficient of x^(n+2) in (1 + x^2)^3*(1 + x + x^2)^(n-3), for n ≥ 3. -/
noncomputable def a (n : ℕ) : ℤ := ((1 + X ^ 2 : ℤ[X]) ^ 3 * (1 + X + X ^ 2) ^ (n - 3)).coeff (n + 2)

/-- Mathar's conjectured recurrence for A026085, for n ≥ 9. -/
theorem main : ∀ n : ℕ, 9 ≤ n →
    ((n : ℤ) + 2) * a n + (-5 * (n : ℤ) - 1) * a (n - 1) + 4 * ((n : ℤ) - 4) * a (n - 2)
      + 8 * ((n : ℤ) - 1) * a (n - 3) + (-5 * (n : ℤ) + 34) * a (n - 4)
      + 3 * (-(n : ℤ) + 7) * a (n - 5) = 0 := by
  sorry

end OMA.S_oeis_a026085
