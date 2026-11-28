import Mathlib

/-!
# A026270: Number of (s(0), s(1), ..., s(n)) such that every s(i) is a nonnegative integer, s(0) = 0, s(1) = 1 = s(n), |s(i) - s(i-1)| <= 1 for i >= 2, |s(2) - s(1)| = 1, |s(3) - s(2)| = 1 if s(2) = 1. Also T(n,n-1), where T is the array in A026268.

Source: https://oeis.org/A026270
Credit: @vivanpoddar

The sequence (offset 2) begins 1, 2, 6, 15, 39, 102, 270, 721, 1941, 5262, 14354, 39372, ...

The conjecture (R. J. Mathar, Jun 23 2013) reads
  Conjecture: (n+3)*a(n) +3*(-n-1)*a(n-1) +(-n-1)*a(n-2) +3*(n-5)*a(n-3)=0.
It is stated here for every n >= 5, the values of n for which all four terms are terms of the
sequence (the offset being 2). Check at n = 5: 8*15 - 18*6 - 6*2 + 0*1 = 0, and at n = 6:
9*39 - 21*15 - 7*6 + 3*2 = 0.

Formalization. The entry defines a(n) as T(n, n-1), where T is the triangle of A026268:
  T(n,k) = 1 for n < 3, T(3,1) = T(3,2) = T(3,3) = 2, T(n,0) = 1, T(n,1) = n-1,
  T(n,n) = T(n-1,n-2) + T(n-1,n-1), otherwise T(n,k) = T(n-1,k-2) + T(n-1,k-1) + T(n-1,k).
This is transcribed literally below for 0 <= k <= n (with T(n, k) = 0 for k > n, outside the
triangle); the rules for rows n >= 4 are applied in the order in which the name lists them. The
definition reproduces the rows 1; 1, 1; 1, 1, 1; 1, 2, 2, 2; 1, 3, 5, 6, 4; 1, 4, 9, 14, 15, 10 of
A026268 and the terms of A026270 above. For n < 2 (before the offset) a(n) is the junk value given
by natural subtraction; the theorem does not involve it.
-/

namespace OMA.S_oeis_a026270

/-- The triangle of A026268: rows 0, 1, 2 consist of 1's, row 3 is 1, 2, 2, 2, and for n ≥ 4:
T(n, 0) = 1, T(n, 1) = n - 1, T(n, n) = T(n-1, n-2) + T(n-1, n-1), and otherwise
T(n, k) = T(n-1, k-2) + T(n-1, k-1) + T(n-1, k); T(n, k) = 0 for k > n. -/
def T : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | 1, k => if k ≤ 1 then 1 else 0
  | 2, k => if k ≤ 2 then 1 else 0
  | 3, k => if k = 0 then 1 else if k ≤ 3 then 2 else 0
  | n + 4, k =>
    if n + 4 < k then 0
    else if k = 0 then 1
    else if k = 1 then n + 3
    else if k = n + 4 then T (n + 3) (n + 2) + T (n + 3) (n + 3)
    else T (n + 3) (k - 2) + T (n + 3) (k - 1) + T (n + 3) k

/-- A026270: a(n) = T(n, n - 1), for n ≥ 2. -/
def a (n : ℕ) : ℕ := T n (n - 1)

/-- Mathar's conjectured recurrence for A026270, for n ≥ 5. -/
theorem main : ∀ n : ℕ, 5 ≤ n →
    ((n : ℤ) + 3) * (a n : ℤ) - 3 * ((n : ℤ) + 1) * (a (n - 1) : ℤ)
      - ((n : ℤ) + 1) * (a (n - 2) : ℤ) + 3 * ((n : ℤ) - 5) * (a (n - 3) : ℤ) = 0 := by
  sorry

end OMA.S_oeis_a026270
