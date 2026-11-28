import Mathlib

/-!
# A127905: Construct triangle in which n-th row is obtained by expanding (1+x+x^3)^n and take the next-to-central column.

Source: https://oeis.org/A127905
Credit: @vivanpoddar

The sequence (offset 0) begins 0, 1, 2, 3, 8, 25, 66, 168, 456, 1269, 3490, 9581, 26544, ...; for n >= 1,
a(n) is the coefficient of x^(n-1) in (1+x+x^3)^n (the column next to the central column x^n of the
triangle), and a(0) = 0. For instance (1+x+x^3)^2 = 1 + 2x + x^2 + 2x^3 + 2x^4 + x^6 gives a(2) = 2,
and the coefficient of x^3 in (1+x+x^3)^4 is 4 + 4 = 8 = a(4).

The conjecture (R. J. Mathar, Feb 23 2015) reads
  Conjecture: 2*(2*n+1)*(n-1)^2*a(n) -2*n*(6*n^2-12*n+5)*a(n-1) +6*n*(n-1)*(2*n-3)*a(n-2)
  -31*n*(n-1)*(n-2)*a(n-3)=0.
It is stated here for every n >= 3, the values of n for which a(n), ..., a(n-3) are terms of the
sequence. Check at n = 3: 2*7*4*3 - 6*23*2 + 18*2*3*1 - 0 = 168 - 276 + 108 = 0.
-/

namespace OMA.S_oeis_a127905

open Polynomial

/-- A127905: a(0) = 0 and, for n ≥ 1, a(n) is the coefficient of x^(n-1) in (1 + x + x^3)^n. -/
noncomputable def a (n : ℕ) : ℤ :=
  if n = 0 then 0 else ((1 + X + X ^ 3 : ℤ[X]) ^ n).coeff (n - 1)

/-- Mathar's conjectured recurrence for A127905, for n ≥ 3. -/
theorem main : ∀ n : ℕ, 3 ≤ n →
    2 * (2 * (n : ℤ) + 1) * ((n : ℤ) - 1) ^ 2 * a n
      - 2 * (n : ℤ) * (6 * (n : ℤ) ^ 2 - 12 * (n : ℤ) + 5) * a (n - 1)
      + 6 * (n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) - 3) * a (n - 2)
      - 31 * (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * a (n - 3) = 0 := by
  sorry

end OMA.S_oeis_a127905
