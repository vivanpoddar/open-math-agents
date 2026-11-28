import Mathlib

/-!
# A027174: a(n) = A027170(2n, n-2).

Source: https://oeis.org/A027174
Credit: @vivanpoddar

The sequence (offset 2) begins 9, 58, 264, 1106, 4495, 18014, 71652, 283760, 1120806, 4419928, ...

A027170 is the triangular array T (4-diamondization of the Pascal triangle) defined in two steps:
  Step 1: t(n,k) = C(n+2,k+1) + C(n+1,k) + C(n+1,k+1) + C(n,k).
  Step 2: T(n,k) = t(n,k) - t(0,0) + 1.
Since t(0,0) = 5 this is T(n,k) = t(n,k) - 4; for example
a(2) = T(4,0) = C(6,1) + C(5,0) + C(5,1) + C(4,0) - 4 = 6 + 1 + 5 + 1 - 4 = 9.

The conjecture (R. J. Mathar, May 06 2026) reads
  Conjecture: D-finite with recurrence -2*(n+3)*(139*n-175)*a(n) +(1279*n^2+1334*n-1089)*a(n-1)
  -2*(167*n+121)*(2*n-3)*a(n-2) +12*(111*n^2+456*n+229)=0.
It is stated here for every n >= 4, the values of n for which a(n), a(n-1) and a(n-2) are terms of the
sequence (the offset being 2). Check at n = 4: -5334*264 + 24711*58 - 7890*9 + 45948 = 0.
-/

namespace OMA.S_oeis_a027174

/-- Step 1 of A027170: t(n,k) = C(n+2,k+1) + C(n+1,k) + C(n+1,k+1) + C(n,k). -/
def t (n k : ℕ) : ℤ :=
  ((n + 2).choose (k + 1) : ℤ) + ((n + 1).choose k : ℤ) + ((n + 1).choose (k + 1) : ℤ) + (n.choose k : ℤ)

/-- Step 2 of A027170: T(n,k) = t(n,k) - t(0,0) + 1. -/
def T (n k : ℕ) : ℤ := t n k - t 0 0 + 1

/-- A027174: a(n) = T(2n, n-2), for n ≥ 2. -/
def a (n : ℕ) : ℤ := T (2 * n) (n - 2)

/-- Mathar's conjectured (inhomogeneous) recurrence for A027174, for n ≥ 4. -/
theorem main : ∀ n : ℕ, 4 ≤ n →
    -2 * ((n : ℤ) + 3) * (139 * (n : ℤ) - 175) * a n
      + (1279 * (n : ℤ) ^ 2 + 1334 * (n : ℤ) - 1089) * a (n - 1)
      - 2 * (167 * (n : ℤ) + 121) * (2 * (n : ℤ) - 3) * a (n - 2)
      + 12 * (111 * (n : ℤ) ^ 2 + 456 * (n : ℤ) + 229) = 0 := by
  sorry

end OMA.S_oeis_a027174
