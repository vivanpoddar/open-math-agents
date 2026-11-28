import Mathlib

/-!
# A055837: T(2n+3, n), where T is the array in A055830.

Source: https://oeis.org/A055837
Credit: @vivanpoddar

The sequence (offset 0) begins 3, 15, 73, 361, 1806, 9122, 46425, 237721, 1223365, 6321965, ...

A055830 is the triangle T read by rows (1; 1, 0; 2, 1, 0; 3, 3, 1, 0; 5, 7, 4, 1, 0; ...), given in its
entry (P. Deléham, Nov 05 2006) by
  T(n,k)=0 if k > n or if k < 0, T(0,0)=1, T(1,1)=0, T(n,k) = T(n-1,k-1) + T(n-1,k) + T(n-2,k).
Together with T(1,0) = 1 (the second row of the triangle is 1, 0) this determines T; for k = 0 the
recurrence reads T(n,0) = T(n-1,0) + T(n-2,0), the Fibonacci numbers.

The conjecture (R. J. Mathar, Mar 13 2016) reads
  Conjecture: 5*n*(n+2)*(11*n-4)*a(n) +(-242*n^3-330*n^2+29*n+42)*a(n-1) -3*(3*n-1)*(11*n+7)*(3*n-2)*a(n-2)=0
It is stated here for every n >= 2, the values of n for which all three terms are terms of the sequence.
Check at n = 2: 720*73 - 3156*15 - 1740*3 = 0.
-/

namespace OMA.S_oeis_a055837

/-- The triangle A055830: T(0,0) = T(1,0) = 1, T(0,k) = T(1,k) = 0 for k ≥ 1, and
T(n,k) = T(n-1,k-1) + T(n-1,k) + T(n-2,k) for n ≥ 2 (the first term is absent for k = 0). -/
def T : ℕ → ℕ → ℤ
  | 0, k => if k = 0 then 1 else 0
  | 1, k => if k = 0 then 1 else 0
  | n + 2, 0 => T (n + 1) 0 + T n 0
  | n + 2, k + 1 => T (n + 1) k + T (n + 1) (k + 1) + T n (k + 1)

/-- A055837: a(n) = T(2n+3, n). -/
def a (n : ℕ) : ℤ := T (2 * n + 3) n

/-- Mathar's conjectured recurrence for A055837, for n ≥ 2. -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    5 * (n : ℤ) * ((n : ℤ) + 2) * (11 * (n : ℤ) - 4) * a n
      + (-242 * (n : ℤ) ^ 3 - 330 * (n : ℤ) ^ 2 + 29 * (n : ℤ) + 42) * a (n - 1)
      - 3 * (3 * (n : ℤ) - 1) * (11 * (n : ℤ) + 7) * (3 * (n : ℤ) - 2) * a (n - 2) = 0 := by
  sorry

end OMA.S_oeis_a055837
