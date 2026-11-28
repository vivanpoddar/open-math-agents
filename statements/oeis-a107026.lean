import Mathlib

/-!
# A107026: Row sums of inverse of Riordan array (1/(1+x),x/(1+x)^4).

Source: https://oeis.org/A107026
Credit: @vivanpoddar

The sequence (offset 0) begins 1, 2, 10, 62, 426, 3112, 23686, 185684, 1488554, 12144248, 100489320,
841268078, ...; the entry gives the generating function
  G.f.: A(x)=y satisfies (2y)^4*x-(y+1)^3*(y-1)=0.

The entry contains two conjectures (R. J. Mathar, Feb 20 2015):
  Conjecture: +189*n*(3*n-1)*(3*n-2)*a(n) +72*(-1034*n^3+3098*n^2-3754*n+1655)*a(n-1)
  +384*(2700*n^3-12828*n^2+20426*n-10785)*a(n-2) +4096*(-1066*n^3+6666*n^2-12950*n+7365)*a(n-3)
  -65536*(4*n-15)*(2*n-7)*(4*n-13)*a(n-4)=0.
  Conjecture: 3*n*(3*n-1)*(3*n-2)*(22*n^2-62*n+43)*a(n)
  +8*(-1892*n^5+8280*n^4-13330*n^3+9660*n^2-3048*n+315)*a(n-1)
  +128*(4*n-7)*(2*n-3)*(4*n-5)*(22*n^2-18*n+3)*a(n-2)=0.
Both are stated here, each for the values of n for which all terms involved are terms of the sequence:
the first for n >= 4 and the second for n >= 2.
First recurrence. Check at n = 4: 83160*426 - 2157768*62 + 14772864*10 - 24588288*2 - 196608*1 = 0.
Second recurrence. Check at n = 2: 840*10 - 14760*2 + 21120*1 = 0.

Formalization. G is the formal power series y of the entry: the solution of
(2*G)^4*X - (G + 1)^3*(G - 1) = 0 with constant term 1 (at X = 0 the equation reads
(G + 1)^3*(G - 1) = 0, and the row sums start with a(0) = 1; the solution with constant term 1 is unique
because the derivative of (G + 1)^3*(G - 1) with respect to G does not vanish at G = 1). a(n) is the
coefficient of X^n in G.
-/

namespace OMA.S_oeis_a107026

open PowerSeries

/-- The two conjectured recurrences for A107026: the first for n ≥ 4, the second for n ≥ 2. -/
theorem main : ∀ G : ℚ⟦X⟧, coeff 0 G = 1 →
    (2 * G) ^ 4 * X - (G + 1) ^ 3 * (G - 1) = 0 →
    (∀ n : ℕ, 4 ≤ n →
        189 * (n : ℚ) * (3 * (n : ℚ) - 1) * (3 * (n : ℚ) - 2) * coeff n G
          + 72 * (-1034 * (n : ℚ) ^ 3 + 3098 * (n : ℚ) ^ 2 - 3754 * (n : ℚ) + 1655) * coeff (n - 1) G
          + 384 * (2700 * (n : ℚ) ^ 3 - 12828 * (n : ℚ) ^ 2 + 20426 * (n : ℚ) - 10785) * coeff (n - 2) G
          + 4096 * (-1066 * (n : ℚ) ^ 3 + 6666 * (n : ℚ) ^ 2 - 12950 * (n : ℚ) + 7365) * coeff (n - 3) G
          - 65536 * (4 * (n : ℚ) - 15) * (2 * (n : ℚ) - 7) * (4 * (n : ℚ) - 13) * coeff (n - 4) G = 0) ∧
    (∀ n : ℕ, 2 ≤ n →
        3 * (n : ℚ) * (3 * (n : ℚ) - 1) * (3 * (n : ℚ) - 2) * (22 * (n : ℚ) ^ 2 - 62 * (n : ℚ) + 43) * coeff n G
          + 8 * (-1892 * (n : ℚ) ^ 5 + 8280 * (n : ℚ) ^ 4 - 13330 * (n : ℚ) ^ 3 + 9660 * (n : ℚ) ^ 2 - 3048 * (n : ℚ) + 315) * coeff (n - 1) G
          + 128 * (4 * (n : ℚ) - 7) * (2 * (n : ℚ) - 3) * (4 * (n : ℚ) - 5) * (22 * (n : ℚ) ^ 2 - 18 * (n : ℚ) + 3) * coeff (n - 2) G = 0) := by
  sorry

end OMA.S_oeis_a107026
