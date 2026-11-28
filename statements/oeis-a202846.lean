import Mathlib

/-!
# A202846: Number of stacks of odd length in all 2ndary structures of size n.

Source: https://oeis.org/A202846
Credit: @vivanpoddar

The sequence (offset 0) begins 0, 0, 0, 1, 3, 6, 16, 44, 113, 290, 749, 1930, ...; the entry gives the
generating function
  G.f.: g(z) = z^2*(1-z^2)^2*S(S - 1)/[(1+z^2)(1 - z + z^2 -2*z^2*S)], where S is defined by
  S = 1 + z*S + z^2*S(S-1) (the g.f. of the secondary structure numbers A004148).

The conjecture (R. J. Mathar, Jul 26 2022) reads
  Conjecture D-finite with recurrence +(n+2)*(13230*n^2-96611*n+147133)*a(n)
  +(-44206*n^3+292903*n^2-261197*n-341332)*a(n-1) +2*(17746*n^3-141629*n^2+231187*n+123600)*a(n-2)
  +2*(-26460*n^3+157889*n^2-64195*n-381418)*a(n-3) +2*(35492*n^3-320849*n^2+745453*n-240088)*a(n-4)
  +2*(-13230*n^3+98869*n^2-160610*n-79637)*a(n-5) +(48722*n^3-428591*n^2+982443*n-433110)*a(n-6)
  -(n-6)*(17746*n^2-68387*n+43705)*a(n-7)=0.
It is stated here for every n >= 7. These are the values of n for which all 8 terms involved are terms
of the sequence.
Check at n = 7: 1072134*44 - 2980122*16 + 1777932*6 - 4340004*3 + 2860476*1 - 1794432*0 + 2154678*0 -
434550*0 = 0.

Remark on the generating function. As printed in the formula section, with the factor (1-z^2)^2, the
series expands to z^3 + 3*z^4 + 5*z^5 + 13*z^6 + ..., which does not reproduce the terms. The Maple
program of the entry uses the factor (1-z^2) to the first power,
  g := z^2*(1-z^2)*S*(S-1)/((1+z^2)*(1-z+z^2-2*z^2*S)),
and this series, z^3 + 3*z^4 + 6*z^5 + 16*z^6 + 44*z^7 + ..., reproduces the terms; it is the one
formalized here.

Formalization. The equation for S(z) reads z^2*S^2 - (1 - z + z^2)*S + 1 = 0, with discriminant
(1 - z + z^2)^2 - 4*z^2 = (1 + z + z^2)*(1 - 3*z + z^2). Below, the Lean variable S denotes the square
root of this discriminant: the formal power series over the rationals with
S^2 = (1 + X + X^2)*(1 - 3*X + X^2) and constant term 1, so that the series S(z) of the entry is
N/(2*z^2) with N = 1 - z + z^2 - S, and 1 - z + z^2 - 2*z^2*S(z) = S. The relation
(1 + z^2)*S*G = z^2*(1 - z^2)*S(z)*(S(z) - 1) becomes, after multiplication by 4*z^2,
4*z^2*(1 + z^2)*S*G = (1 - z^2)*N*(N - 2*z^2). G is characterized by this relation (the factor
4*X^2*(1 + X^2)*S is a nonzero power series, and multiplication by a nonzero power series is
injective). a(n) is the coefficient of X^n in G.
-/

namespace OMA.S_oeis_a202846

open PowerSeries

/-- The conjectured recurrence for A202846, for n ≥ 7. -/
theorem main : ∀ S G : ℚ⟦X⟧, S ^ 2 = (1 + X + X ^ 2) * (1 - 3 * X + X ^ 2) →
    coeff 0 S = 1 →
    4 * X ^ 2 * (1 + X ^ 2) * S * G
      = (1 - X ^ 2) * (1 - X + X ^ 2 - S) * (1 - X - X ^ 2 - S) →
    ∀ n : ℕ, 7 ≤ n →
      ((n : ℚ) + 2) * (13230 * (n : ℚ) ^ 2 - 96611 * (n : ℚ) + 147133) * coeff n G
        + (-44206 * (n : ℚ) ^ 3 + 292903 * (n : ℚ) ^ 2 - 261197 * (n : ℚ) - 341332) * coeff (n - 1) G
        + 2 * (17746 * (n : ℚ) ^ 3 - 141629 * (n : ℚ) ^ 2 + 231187 * (n : ℚ) + 123600) * coeff (n - 2) G
        + 2 * (-26460 * (n : ℚ) ^ 3 + 157889 * (n : ℚ) ^ 2 - 64195 * (n : ℚ) - 381418) * coeff (n - 3) G
        + 2 * (35492 * (n : ℚ) ^ 3 - 320849 * (n : ℚ) ^ 2 + 745453 * (n : ℚ) - 240088) * coeff (n - 4) G
        + 2 * (-13230 * (n : ℚ) ^ 3 + 98869 * (n : ℚ) ^ 2 - 160610 * (n : ℚ) - 79637) * coeff (n - 5) G
        + (48722 * (n : ℚ) ^ 3 - 428591 * (n : ℚ) ^ 2 + 982443 * (n : ℚ) - 433110) * coeff (n - 6) G
        - ((n : ℚ) - 6) * (17746 * (n : ℚ) ^ 2 - 68387 * (n : ℚ) + 43705) * coeff (n - 7) G = 0 := by
  sorry

end OMA.S_oeis_a202846
