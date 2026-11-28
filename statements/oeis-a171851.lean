import Mathlib

/-!
# A171851: The difference between the area under a peakless Motzkin path and the number of its U-steps, summed over all peakless Motzkin paths of length n (n>=0).

Source: https://oeis.org/A171851
Credit: @vivanpoddar

The sequence (offset 0) begins 0, 0, 0, 1, 4, 14, 46, 140, 412, 1186, 3354, 9368, ...; the entry gives
the generating function
  G.f.: z^3*g^2(1 - 2z + 2zg)/(1 - z + z^2 - 2z^2*g)^2, where g=g(z) satisfies
  g = 1 + zg + z^2*g(g - 1).

The conjecture (R. J. Mathar, Jul 22 2022) reads
  Conjecture D-finite with recurrence -2*(n+2)*(1088*n-6417)*a(n) +(10968*n^2-55789*n-59252)*a(n-1)
  +2*(-6704*n^2+45808*n-27647)*a(n-2) +2*(2264*n^2-18729*n+42256)*a(n-3)
  +2*(-11968*n^2+82555*n-88362)*a(n-4) +(24904*n^2-243375*n+511724)*a(n-5)
  +4*(-1088*n^2+9137*n-25680)*a(n-6) +2*(6616*n^2-65333*n+164938)*a(n-7)
  -2*(5616*n-25895)*(n-7)*a(n-8) +(2264*n-10805)*(n-8)*a(n-9)=0.
It is stated here for every n >= 9. These are the values of n for which all 10 terms involved are
terms of the sequence.
Check at n = 9: - 74250*1186 + 327055*412 - 316798*140 + 114158*46 - 629550*14 + 338573*4 - 126300*1 +
225674*0 - 98596*0 + 9571*0 = 0.

Formalization. The equation for g reads z^2*g^2 - (1 - z + z^2)*g + 1 = 0, with discriminant
(1 - z + z^2)^2 - 4*z^2 = (1 + z + z^2)*(1 - 3*z + z^2); its power series solution is
g = (1 - z + z^2 - S)/(2*z^2), where S is the formal power series over the rationals with
S^2 = (1 + X + X^2)*(1 - 3*X + X^2) and constant term 1 (the constant term selects the branch of the
square root). Then 1 - z + z^2 - 2*z^2*g = S and
1 - 2*z + 2*z*g = (1 - z^2 - S)/z, so that the generating function G of the entry satisfies
4*z^2*S^2*G = (1 - z + z^2 - S)^2*(1 - z^2 - S). G is characterized by this relation
(multiplication by X^2*(1 + X + X^2)*(1 - 3*X + X^2) is injective on power series). a(n) is the
coefficient of X^n in G.
-/

namespace OMA.S_oeis_a171851

open PowerSeries

/-- The conjectured recurrence for A171851, for n ≥ 9. -/
theorem main : ∀ S G : ℚ⟦X⟧, S ^ 2 = (1 + X + X ^ 2) * (1 - 3 * X + X ^ 2) →
    coeff 0 S = 1 →
    4 * X ^ 2 * ((1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) * G
      = (1 - X + X ^ 2 - S) ^ 2 * (1 - X ^ 2 - S) →
    ∀ n : ℕ, 9 ≤ n →
      -2 * ((n : ℚ) + 2) * (1088 * (n : ℚ) - 6417) * coeff n G
        + (10968 * (n : ℚ) ^ 2 - 55789 * (n : ℚ) - 59252) * coeff (n - 1) G
        + 2 * (-6704 * (n : ℚ) ^ 2 + 45808 * (n : ℚ) - 27647) * coeff (n - 2) G
        + 2 * (2264 * (n : ℚ) ^ 2 - 18729 * (n : ℚ) + 42256) * coeff (n - 3) G
        + 2 * (-11968 * (n : ℚ) ^ 2 + 82555 * (n : ℚ) - 88362) * coeff (n - 4) G
        + (24904 * (n : ℚ) ^ 2 - 243375 * (n : ℚ) + 511724) * coeff (n - 5) G
        + 4 * (-1088 * (n : ℚ) ^ 2 + 9137 * (n : ℚ) - 25680) * coeff (n - 6) G
        + 2 * (6616 * (n : ℚ) ^ 2 - 65333 * (n : ℚ) + 164938) * coeff (n - 7) G
        - 2 * (5616 * (n : ℚ) - 25895) * ((n : ℚ) - 7) * coeff (n - 8) G
        + (2264 * (n : ℚ) - 10805) * ((n : ℚ) - 8) * coeff (n - 9) G = 0 := by
  sorry

end OMA.S_oeis_a171851
