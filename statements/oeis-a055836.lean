import Mathlib

/-!
# A055836: T(2n+2, n), where T is the array in A055830.

Source: https://oeis.org/A055836
Credit: @vivanpoddar

The sequence (offset 0) begins 2, 7, 31, 145, 701, 3458, 17298, 87417, 445225, 2281565, ...

A055830 is the triangle T read by rows (1; 1, 0; 2, 1, 0; 3, 3, 1, 0; 5, 7, 4, 1, 0; ...), given in its
entry (P. Deléham, Nov 05 2006) by
  T(n,k)=0 if k > n or if k < 0, T(0,0)=1, T(1,1)=0, T(n,k) = T(n-1,k-1) + T(n-1,k) + T(n-2,k).
Together with T(1,0) = 1 (the second row of the triangle is 1, 0) this determines T; for k = 0 the
recurrence reads T(n,0) = T(n-1,0) + T(n-2,0), the Fibonacci numbers.

The conjecture (R. J. Mathar, Mar 13 2016) reads
  Conjecture: 5*n*(n+1)*(7*n-5)*a(n) - n*(154*n^2+2*n-77)*a(n-1) - 3*(3*n-4)*(7*n+2)*(3*n-2)*a(n-2) = 0
It is stated here for every n >= 2, the values of n for which all three terms are terms of the sequence.
Check at n = 2: 270*31 - 1086*7 - 384*2 = 0.
-/

namespace OMA.S_oeis_a055836

/-- The triangle A055830: T(0,0) = T(1,0) = 1, T(0,k) = T(1,k) = 0 for k ≥ 1, and
T(n,k) = T(n-1,k-1) + T(n-1,k) + T(n-2,k) for n ≥ 2 (the first term is absent for k = 0). -/
def T : ℕ → ℕ → ℤ
  | 0, k => if k = 0 then 1 else 0
  | 1, k => if k = 0 then 1 else 0
  | n + 2, 0 => T (n + 1) 0 + T n 0
  | n + 2, k + 1 => T (n + 1) k + T (n + 1) (k + 1) + T n (k + 1)

/-- A055836: a(n) = T(2n+2, n). -/
def a (n : ℕ) : ℤ := T (2 * n + 2) n

/-- Mathar's conjectured recurrence for A055836, for n ≥ 2. -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    5 * (n : ℤ) * ((n : ℤ) + 1) * (7 * (n : ℤ) - 5) * a n
      - (n : ℤ) * (154 * (n : ℤ) ^ 2 + 2 * (n : ℤ) - 77) * a (n - 1)
      - 3 * (3 * (n : ℤ) - 4) * (7 * (n : ℤ) + 2) * (3 * (n : ℤ) - 2) * a (n - 2) = 0 := by
  sorry

end OMA.S_oeis_a055836
