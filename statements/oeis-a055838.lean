import Mathlib

/-!
# A055838: T(2n+4, n), where T is the array in A055830.

Source: https://oeis.org/A055838
Credit: @vivanpoddar

The sequence (offset 0) begins 5, 30, 162, 850, 4425, 22995, 119560, 622512, 3246750, 16963375, ...

A055830 is the triangle T read by rows (1; 1, 0; 2, 1, 0; 3, 3, 1, 0; 5, 7, 4, 1, 0; ...), given in its
entry (P. Deléham, Nov 05 2006) by
  T(n,k)=0 if k > n or if k < 0, T(0,0)=1, T(1,1)=0, T(n,k) = T(n-1,k-1) + T(n-1,k) + T(n-2,k).
Together with T(1,0) = 1 (the second row of the triangle is 1, 0) this determines T; for k = 0 the
recurrence reads T(n,0) = T(n-1,0) + T(n-2,0), the Fibonacci numbers.

The conjecture (R. J. Mathar, Mar 13 2016) reads
  Conjecture: 5*n*(n+3)*(n-1)*a(n) -2*(n-1)*(11*n+8)*(n+2)*a(n-1) -3*(3*n-1)*(3*n-2)*(n+1)*a(n-2)=0
It is stated here for every n >= 2, the values of n for which all three terms are terms of the sequence.
Check at n = 2: 50*162 - 240*30 - 180*5 = 0.
-/

namespace OMA.S_oeis_a055838

/-- The triangle A055830: T(0,0) = T(1,0) = 1, T(0,k) = T(1,k) = 0 for k ≥ 1, and
T(n,k) = T(n-1,k-1) + T(n-1,k) + T(n-2,k) for n ≥ 2 (the first term is absent for k = 0). -/
def T : ℕ → ℕ → ℤ
  | 0, k => if k = 0 then 1 else 0
  | 1, k => if k = 0 then 1 else 0
  | n + 2, 0 => T (n + 1) 0 + T n 0
  | n + 2, k + 1 => T (n + 1) k + T (n + 1) (k + 1) + T n (k + 1)

/-- A055838: a(n) = T(2n+4, n). -/
def a (n : ℕ) : ℤ := T (2 * n + 4) n

/-- Mathar's conjectured recurrence for A055838, for n ≥ 2. -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    5 * (n : ℤ) * ((n : ℤ) + 3) * ((n : ℤ) - 1) * a n
      - 2 * ((n : ℤ) - 1) * (11 * (n : ℤ) + 8) * ((n : ℤ) + 2) * a (n - 1)
      - 3 * (3 * (n : ℤ) - 1) * (3 * (n : ℤ) - 2) * ((n : ℤ) + 1) * a (n - 2) = 0 := by
  sorry

end OMA.S_oeis_a055838
