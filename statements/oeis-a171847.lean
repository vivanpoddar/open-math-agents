import Mathlib

/-!
# A171847: Total area under all peakless Motzkin paths of length n (n>=0).

Source: https://oeis.org/A171847
Credit: @vivanpoddar

The sequence (offset 0) begins 0, 0, 0, 2, 7, 22, 68, 198, 563, 1578, 4367, 11980, ...; the entry gives
the generating function
  G.f.: z^2*(g^2 -1)/((1+z+z^2)(1-3z+z^2)), where g=g(z) satisfies g = 1 + zg + z^2*g(g - 1).

The conjecture (R. J. Mathar, Jul 22 2022) reads
  Conjecture D-finite with recurrence (n+2)*a(n) +5*(-n-1)*a(n-1) +(7*n-4)*a(n-2) +2*(-3*n+7)*a(n-3)
  +(13*n-18)*a(n-4) +11*(-n+3)*a(n-5) +(13*n-60)*a(n-6) +2*(-3*n+11)*a(n-7) +(7*n-38)*a(n-8)
  +5*(-n+7)*a(n-9) +(n-8)*a(n-10)=0.
It is stated here for every n >= 10, the values of n for which all eleven terms are terms of the
sequence.

Formalization. The equation for g reads z^2*g^2 - (1 - z + z^2)*g + 1 = 0, with discriminant
(1 - z + z^2)^2 - 4*z^2 = (1 + z + z^2)*(1 - 3*z + z^2); the power series solution is
g = (1 - z + z^2 - S)/(2*z^2), where S is the formal power series over the rationals with
S^2 = (1 + X + X^2)*(1 - 3*X + X^2) and constant term 1 (the constant term selects the branch of the
square root). By the equation for g, z^2*(g^2 - 1) = (1 - z + z^2)*g - 1 - z^2, so that
2*z^2*(1 + z + z^2)*(1 - 3*z + z^2)*G = (1 - z + z^2)*(1 - z + z^2 - S) - 2*z^2*(1 + z^2). The
generating function G is characterized by this relation (multiplication by
X^2*(1 + X + X^2)*(1 - 3*X + X^2) is injective on power series). a(n) is the coefficient of X^n in G.
-/

namespace OMA.S_oeis_a171847

open PowerSeries

/-- Mathar's conjectured recurrence for the total area under peakless Motzkin paths (A171847), for n ≥ 10. -/
theorem main : ∀ S G : ℚ⟦X⟧, S ^ 2 = (1 + X + X ^ 2) * (1 - 3 * X + X ^ 2) →
    coeff 0 S = 1 →
    2 * X ^ 2 * (1 + X + X ^ 2) * (1 - 3 * X + X ^ 2) * G = (1 - X + X ^ 2) * (1 - X + X ^ 2 - S) - 2 * X ^ 2 * (1 + X ^ 2) →
    ∀ n : ℕ, 10 ≤ n →
      ((n : ℚ) + 2) * coeff n G + 5 * (-(n : ℚ) - 1) * coeff (n - 1) G + (7 * (n : ℚ) - 4) * coeff (n - 2) G
        + 2 * (-3 * (n : ℚ) + 7) * coeff (n - 3) G + (13 * (n : ℚ) - 18) * coeff (n - 4) G
        + 11 * (-(n : ℚ) + 3) * coeff (n - 5) G + (13 * (n : ℚ) - 60) * coeff (n - 6) G
        + 2 * (-3 * (n : ℚ) + 11) * coeff (n - 7) G + (7 * (n : ℚ) - 38) * coeff (n - 8) G
        + 5 * (-(n : ℚ) + 7) * coeff (n - 9) G + ((n : ℚ) - 8) * coeff (n - 10) G = 0 := by
  sorry

end OMA.S_oeis_a171847
