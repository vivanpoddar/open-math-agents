import Mathlib

/-!
# A286282: Stage at which Ken Knowlton's elevator (version 2) reaches floor n for the first time.

Source: https://oeis.org/A286282
Credit: @vivanpoddar

The sequence (offset 1) begins 1, 2, 5, 18, 79, 408, 2469, 17314, 138555, 1247052, ...; the entry gives
the formula
  a(n) = 2*A002627(n-1) - (n-2). - N. J. A. Sloane, May 15 2017
where A002627 (0, 1, 3, 10, 41, 206, 1237, ...) is defined by b(0) = 0 and b(n) = n*b(n-1) + 1.
For example a(4) = 2*10 - 2 = 18 and a(5) = 2*41 - 3 = 79.

The entry contains two conjectures (R. J. Mathar, May 21 2017):
  Conjecture: a(n) +(-n-2)*a(n-1) +3*(n-1)*a(n-2) +(-3*n+8)*a(n-3) +(n-4)*a(n-4)=0.
  Conjecture: (n+1)*a(n) +(-n^2+3*n-27)*a(n-1) +3*(-n^2+10*n-13)*a(n-2) +(n-3)*(4*n-17)*a(n-3)=0.
Both are stated here, each for the values of n for which all terms involved are terms of the sequence
(the offset being 1): the first for n >= 5 and the second for n >= 4. Checks: the first at n = 5,
79 - 7*18 + 12*5 - 7*2 + 1*1 = 0; the second at n = 4, 5*18 - 31*5 + 33*2 - 1*1 = 0.
-/

namespace OMA.S_oeis_a286282

/-- A002627: b(0) = 0 and b(n) = n*b(n-1) + 1. -/
def b : ℕ → ℤ
  | 0 => 0
  | n + 1 => ((n : ℤ) + 1) * b n + 1

/-- A286282 by the formula of the entry: a(n) = 2*A002627(n-1) - (n-2), for n ≥ 1. -/
def a (n : ℕ) : ℤ := 2 * b (n - 1) - ((n : ℤ) - 2)

/-- Mathar's two conjectured recurrences for A286282: the one of order 4 for n ≥ 5 and the one of
order 3 for n ≥ 4. -/
theorem main :
    (∀ n : ℕ, 5 ≤ n →
      a n + (-(n : ℤ) - 2) * a (n - 1) + 3 * ((n : ℤ) - 1) * a (n - 2)
        + (-3 * (n : ℤ) + 8) * a (n - 3) + ((n : ℤ) - 4) * a (n - 4) = 0) ∧
    (∀ n : ℕ, 4 ≤ n →
      ((n : ℤ) + 1) * a n + (-(n : ℤ) ^ 2 + 3 * (n : ℤ) - 27) * a (n - 1)
        + 3 * (-(n : ℤ) ^ 2 + 10 * (n : ℤ) - 13) * a (n - 2)
        + ((n : ℤ) - 3) * (4 * (n : ℤ) - 17) * a (n - 3) = 0) := by
  sorry

end OMA.S_oeis_a286282
