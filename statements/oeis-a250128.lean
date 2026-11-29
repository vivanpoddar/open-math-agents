import Mathlib

/-!
# A250128: Number of triforces generated at iteration n in a Koch-Sierpinski Ninja Star.

Source: https://oeis.org/A250128
Credit: @vivanpoddar

The sequence (offset 0) begins 0, 1, 3, 9, 30, 96, 309, 996, 3207, 10329, 33267, 107142, 345072, 1111371, ...
The entry records the following conjectures (Colin Barker, Nov 13 2014):
  (F1) a(n) = 2*a(n-1) + 3*a(n-2) + 3*a(n-3).
  (F2) G.f.: -x*(x+1) / (3*x^3 + 3*x^2 + 2*x - 1). (empirical)

Reading: the sequence is taken to be the one given by the terms a(0), ..., a(2) of the
DATA section and the conjectured recurrence (F1) for n >= 3 (with a(n) = 0 below the offset),
and the theorem states that the conjectured generating function (F2) is the generating function
of this sequence. The identity is stated after multiplying by the denominator of (F2).

Numerical check (Python): the recurrence with these initial terms reproduces all 21 terms
of the DATA section, and the expansion of (F2) agrees with it for the first 200 coefficients.
-/

namespace OMA.S_oeis_a250128

open PowerSeries

/-- A250128: the initial terms of the entry and the conjectured recurrence (F1) for `n ≥ 3`. -/
def a : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | n + 3 => 2 * a (n + 2) + 3 * a (n + 1) + 3 * a (n + 0)

/-- The conjectured generating function (F2). -/
theorem main :
    PowerSeries.mk a * (3 * X ^ 3 + 3 * X ^ 2 + 2 * X - 1) = (-X * (X+1) : PowerSeries ℤ) := by
  sorry

end OMA.S_oeis_a250128
