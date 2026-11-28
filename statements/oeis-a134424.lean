import Mathlib

/-!
# A134424: Area under all paths in the first quadrant from (0,0) to (n,0) using steps U=(1,1), D=(1,-1), h=(1,0) and H=(2,0).

Source: https://oeis.org/A134424
Credit: @vivanpoddar

The sequence (offset 0) begins 0, 0, 1, 4, 21, 80, 316, 1152, 4186, 14812, 52020, 180616, ...; the
entry gives the generating function
  G.f.: z^2*(1+z^2)*g^2/((1+z-z^2)*(1-3*z-z^2)), where g=1+z*g+z^2*g+z^2*g^2 (g is the g.f. of
  A128720).

The conjecture (R. J. Mathar, Jul 24 2022) reads
  Conjecture D-finite with recurrence -(n+2)*(5*n-7)*a(n) -(n+1)*(5*n-127)*a(n-1)
  +(135*n^2-655*n-42)*a(n-2) +2*(5*n^2-275*n-108)*a(n-3) +(-725*n^2+4941*n-5734)*a(n-4)
  +(-235*n^2+1880*n-1173)*a(n-5) +(725*n^2-6659*n+12606)*a(n-6) +2*(5*n^2+195*n-1988)*a(n-7)
  +(-135*n^2+1505*n-3358)*a(n-8) -(5*n+87)*(n-9)*a(n-9) +(5*n-33)*(n-10)*a(n-10)=0.
It is stated here for every n >= 10. These are the values of n for which all 11 terms involved are
terms of the sequence.
Check at n = 10: - 516*52020 + 847*14812 + 6908*4186 - 4716*1152 - 28824*316 - 5873*80 + 18516*21 +
924*4 - 1808*1 - 137*0 + 0*0 = 0.

Formalization. The equation for g reads z^2*g^2 - (1 - z - z^2)*g + 1 = 0, with discriminant
(1 - z - z^2)^2 - 4*z^2 = (1 + z - z^2)*(1 - 3*z - z^2); its power series solution is
g = (1 - z - z^2 - S)/(2*z^2), where S is the formal power series over the rationals with
S^2 = (1 + X - X^2)*(1 - 3*X - X^2) and constant term 1 (the constant term selects the branch of the
square root). By the equation for g, z^2*g^2 = (1 - z - z^2)*g - 1, so that
2*z^2*(1 + z - z^2)*(1 - 3*z - z^2)*G = (1 + z^2)*((1 - z - z^2)*(1 - z - z^2 - S) - 2*z^2). G is
characterized by this relation (multiplication by X^2*(1 + X - X^2)*(1 - 3*X - X^2) is injective on
power series). a(n) is the coefficient of X^n in G.
-/

namespace OMA.S_oeis_a134424

open PowerSeries

/-- The conjectured recurrence for A134424, for n ≥ 10. -/
theorem main : ∀ S G : ℚ⟦X⟧, S ^ 2 = (1 + X - X ^ 2) * (1 - 3 * X - X ^ 2) →
    coeff 0 S = 1 →
    2 * X ^ 2 * ((1 + X - X ^ 2) * (1 - 3 * X - X ^ 2)) * G
      = (1 + X ^ 2) * ((1 - X - X ^ 2) * (1 - X - X ^ 2 - S) - 2 * X ^ 2) →
    ∀ n : ℕ, 10 ≤ n →
      -((n : ℚ) + 2) * (5 * (n : ℚ) - 7) * coeff n G
        - ((n : ℚ) + 1) * (5 * (n : ℚ) - 127) * coeff (n - 1) G
        + (135 * (n : ℚ) ^ 2 - 655 * (n : ℚ) - 42) * coeff (n - 2) G
        + 2 * (5 * (n : ℚ) ^ 2 - 275 * (n : ℚ) - 108) * coeff (n - 3) G
        + (-725 * (n : ℚ) ^ 2 + 4941 * (n : ℚ) - 5734) * coeff (n - 4) G
        + (-235 * (n : ℚ) ^ 2 + 1880 * (n : ℚ) - 1173) * coeff (n - 5) G
        + (725 * (n : ℚ) ^ 2 - 6659 * (n : ℚ) + 12606) * coeff (n - 6) G
        + 2 * (5 * (n : ℚ) ^ 2 + 195 * (n : ℚ) - 1988) * coeff (n - 7) G
        + (-135 * (n : ℚ) ^ 2 + 1505 * (n : ℚ) - 3358) * coeff (n - 8) G
        - (5 * (n : ℚ) + 87) * ((n : ℚ) - 9) * coeff (n - 9) G
        + (5 * (n : ℚ) - 33) * ((n : ℚ) - 10) * coeff (n - 10) G = 0 := by
  sorry

end OMA.S_oeis_a134424
