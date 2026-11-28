import Mathlib

/-!
# A027175: a(n) = A027170(2n-1, n-1).

Source: https://oeis.org/A027175
Credit: @vivanpoddar

The sequence (offset 1) begins 3, 19, 76, 283, 1046, 3890, 14582, 55051, 209062, 797806, ...

A027170 is the triangular array T (4-diamondization of the Pascal triangle) defined in two steps:
  Step 1: t(n,k) = C(n+2,k+1) + C(n+1,k) + C(n+1,k+1) + C(n,k).
  Step 2: T(n,k) = t(n,k) - t(0,0) + 1.
Since t(0,0) = 5 this is T(n,k) = t(n,k) - 4; for example
a(2) = T(3,1) = C(5,2) + C(4,1) + C(4,2) + C(3,1) - 4 = 10 + 4 + 6 + 3 - 4 = 19.

The conjecture (R. J. Mathar, May 06 2026) reads
  Conjecture: D-finite with recurrence 2*(n+1)*a(n) +(-7*n-5)*a(n-1) +2*(-2*n+3)*a(n-2)
  +12*(-3*n+1)=0.
It is stated here for every n >= 3, the values of n for which a(n), a(n-1) and a(n-2) are terms of the
sequence (the offset being 1). Check at n = 3: 8*76 - 26*19 - 6*3 - 96 = 0; at n = 4:
10*283 - 33*76 - 10*19 - 132 = 0.
-/

namespace OMA.S_oeis_a027175

/-- Step 1 of A027170: t(n,k) = C(n+2,k+1) + C(n+1,k) + C(n+1,k+1) + C(n,k). -/
def t (n k : ℕ) : ℤ :=
  ((n + 2).choose (k + 1) : ℤ) + ((n + 1).choose k : ℤ) + ((n + 1).choose (k + 1) : ℤ) + (n.choose k : ℤ)

/-- Step 2 of A027170: T(n,k) = t(n,k) - t(0,0) + 1. -/
def T (n k : ℕ) : ℤ := t n k - t 0 0 + 1

/-- A027175: a(n) = T(2n-1, n-1), for n ≥ 1. -/
def a (n : ℕ) : ℤ := T (2 * n - 1) (n - 1)

/-- Mathar's conjectured (inhomogeneous) recurrence for A027175, for n ≥ 3. -/
theorem main : ∀ n : ℕ, 3 ≤ n →
    2 * ((n : ℤ) + 1) * a n + (-7 * (n : ℤ) - 5) * a (n - 1) + 2 * (-2 * (n : ℤ) + 3) * a (n - 2)
      + 12 * (-3 * (n : ℤ) + 1) = 0 := by
  sorry

end OMA.S_oeis_a027175
