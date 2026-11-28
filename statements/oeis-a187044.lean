import Mathlib

/-!
# A187044: Row sums of number triangle A070895.

Source: https://oeis.org/A187044
Credit: @vivanpoddar

The sequence (offset 0) begins 1, 2, 4, 9, 22, 59, 170, 525, 1716, 5917, 21362, 80533, ...

A070895 is the triangle read by rows defined by
  T(n+1,k) = T(n,k) + n*T(n-1,k), starting with T(n,n) = 1 and T(n,k) = 0 if n < k
(rows 1; 1, 1; 2, 1, 1; 4, 3, 1, 1; 10, 6, 4, 1, 1; ...), and a(n) = Sum_{k=0..n} T(n,k).

The conjecture (R. J. Mathar, Sep 29 2012) reads
  Conjecture: a(n) -2*a(n-1) +(2-n)*a(n-2) +(n-2)*a(n-3)=0.
It is stated here for every n >= 3, the values of n for which all four terms are terms of the sequence.
Check at n = 3: 9 - 2*4 - 1*2 + 1*1 = 0; at n = 4: 22 - 2*9 - 2*4 + 2*2 = 0.
-/

namespace OMA.S_oeis_a187044

/-- The triangle A070895: T(n,n) = 1, T(n,k) = 0 for k > n, and
T(n+1,k) = T(n,k) + n*T(n-1,k) for k ≤ n (for n = 0 this reads T(1,0) = T(0,0)). -/
def T : ℕ → ℕ → ℤ
  | 0, k => if k = 0 then 1 else 0
  | 1, k => if k ≤ 1 then 1 else 0
  | n + 2, k =>
    if k = n + 2 then 1 else if n + 2 < k then 0 else T (n + 1) k + ((n : ℤ) + 1) * T n k

/-- A187044: the row sums of the triangle A070895. -/
def a (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), T n k

/-- Mathar's conjectured recurrence for the row sums A187044, for n ≥ 3. -/
theorem main : ∀ n : ℕ, 3 ≤ n →
    a n - 2 * a (n - 1) + (2 - (n : ℤ)) * a (n - 2) + ((n : ℤ) - 2) * a (n - 3) = 0 := by
  sorry

end OMA.S_oeis_a187044
