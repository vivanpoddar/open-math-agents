import Mathlib

/-!
# A171854: Number of ladders in all peakless Motzkin paths of length n (n>=0).

Source: https://oeis.org/A171854
Credit: @vivanpoddar

The sequence (offset 0) begins 0, 0, 0, 1, 3, 7, 19, 50, 129, 334, 862, 2220, ...; the entry gives the
generating function
  G.f. = z^2*(1-z^2)*g^2*(g-1)/(1-z^2*g^2), where g=g(z) is the g.f. of the number of peakless
  Motzkin paths (A004148), defined by g = 1 + z*g + z^2*g*(g-1).

The conjecture (R. J. Mathar, Jul 22 2022) reads
  Conjecture D-finite with recurrence -(n+2)*(1390*n-8929)*a(n) +(4884*n^2-25542*n-20107)*a(n-1)
  +(60*n^2-6110*n-2249)*a(n-2) +(-5080*n^2+49134*n-115735)*a(n-3) +(-8476*n^2+66210*n-98877)*a(n-4)
  +(-3652*n^2+41338*n-109281)*a(n-5) +(2878*n-9993)*(n-7)*a(n-6)=0.
It is stated here for every n >= 7. The relation fails for some smaller n (the terms of the entry do
not satisfy it at n = 6).
Check at n = 7: - 7209*50 + 40415*19 - 42079*7 - 20717*3 - 50731*1 + 1137*0 + 0*0 = 0.

Formalization. The equation for g reads z^2*g^2 - (1 - z + z^2)*g + 1 = 0, with discriminant
(1 - z + z^2)^2 - 4*z^2 = (1 + z + z^2)*(1 - 3*z + z^2); its power series solution is
g = (1 - z + z^2 - S)/(2*z^2), where S is the formal power series over the rationals with
S^2 = (1 + X + X^2)*(1 - 3*X + X^2) and constant term 1 (the constant term selects the branch of the
square root). Writing N = 1 - z + z^2 - S = 2*z^2*g, the
relation (1 - z^2*g^2)*G = z^2*(1 - z^2)*g^2*(g - 1) becomes, after multiplication by 8*z^4,
(8*z^4 - 2*z^2*N^2)*G = (1 - z^2)*N^2*(N - 2*z^2). G is characterized by this relation (the factor
8*X^4 - 2*X^2*N^2 is a nonzero power series, and multiplication by a nonzero power series is
injective). a(n) is the coefficient of X^n in G.
-/

namespace OMA.S_oeis_a171854

open PowerSeries

/-- The conjectured recurrence for A171854, for n ≥ 7. -/
theorem main : ∀ S G : ℚ⟦X⟧, S ^ 2 = (1 + X + X ^ 2) * (1 - 3 * X + X ^ 2) →
    coeff 0 S = 1 →
    (8 * X ^ 4 - 2 * X ^ 2 * (1 - X + X ^ 2 - S) ^ 2) * G
      = (1 - X ^ 2) * (1 - X + X ^ 2 - S) ^ 2 * (1 - X - X ^ 2 - S) →
    ∀ n : ℕ, 7 ≤ n →
      -((n : ℚ) + 2) * (1390 * (n : ℚ) - 8929) * coeff n G
        + (4884 * (n : ℚ) ^ 2 - 25542 * (n : ℚ) - 20107) * coeff (n - 1) G
        + (60 * (n : ℚ) ^ 2 - 6110 * (n : ℚ) - 2249) * coeff (n - 2) G
        + (-5080 * (n : ℚ) ^ 2 + 49134 * (n : ℚ) - 115735) * coeff (n - 3) G
        + (-8476 * (n : ℚ) ^ 2 + 66210 * (n : ℚ) - 98877) * coeff (n - 4) G
        + (-3652 * (n : ℚ) ^ 2 + 41338 * (n : ℚ) - 109281) * coeff (n - 5) G
        + (2878 * (n : ℚ) - 9993) * ((n : ℚ) - 7) * coeff (n - 6) G = 0 := by
  sorry

end OMA.S_oeis_a171854
