import Mathlib

/-!
# A178520: Number of ordered trees with n edges and with no vertex of outdegree 2 that have two leaves as their two children.

Source: https://oeis.org/A178520
Credit: @vivanpoddar

The sequence (offset 0) begins 1, 1, 1, 4, 11, 32, 98, 309, 998, 3285, 10981, 37178, ...; the entry
gives the generating function
  G.f.: G=G(z) satisfies (G+z^2)*(1-z*G)=1.

The conjecture (R. J. Mathar, Jan 28 2020) reads
  Conjecture D-finite with recurrence: (n+1)*a(n) +(n+2)*a(n-1) +(n+9)*a(n-2) +(-82*n+203)*a(n-3)
  +5*(2*n-9)*a(n-4) +21*(2*n-11)*a(n-5) +(n-8)*a(n-6) +5*(n-9)*a(n-7) +21*(n-10)*a(n-8)=0.
It is stated here for every n >= 8. These are the values of n for which all 9 terms involved are terms
of the sequence.
Check at n = 8: 9*998 + 10*309 + 17*98 - 453*32 + 35*11 + 105*4 + 0*1 - 5*1 - 42*1 = 0.

Formalization. The equation (G + z^2)*(1 - z*G) = 1 reads z*G^2 - (1 - z^3)*G + 1 - z^2 = 0, with
discriminant (1 - z^3)^2 - 4*z*(1 - z^2); its power series solution is G = (1 - z^3 - S)/(2*z), where S
is the formal power series over the rationals with S^2 = (1 - X^3)^2 - 4*X*(1 - X^2) and constant
term 1 (the constant term selects the branch of the square root). G is characterized by the relation
2*X*G = 1 - X^3 - S (multiplication by X is injective on power series). a(n) is the coefficient of
X^n in G.
-/

namespace OMA.S_oeis_a178520

open PowerSeries

/-- The conjectured recurrence for A178520, for n ≥ 8. -/
theorem main : ∀ S G : ℚ⟦X⟧, S ^ 2 = (1 - X ^ 3) ^ 2 - 4 * X * (1 - X ^ 2) →
    coeff 0 S = 1 →
    2 * X * G = 1 - X ^ 3 - S →
    ∀ n : ℕ, 8 ≤ n →
      ((n : ℚ) + 1) * coeff n G + ((n : ℚ) + 2) * coeff (n - 1) G + ((n : ℚ) + 9) * coeff (n - 2) G
        + (-82 * (n : ℚ) + 203) * coeff (n - 3) G + 5 * (2 * (n : ℚ) - 9) * coeff (n - 4) G
        + 21 * (2 * (n : ℚ) - 11) * coeff (n - 5) G + ((n : ℚ) - 8) * coeff (n - 6) G
        + 5 * ((n : ℚ) - 9) * coeff (n - 7) G + 21 * ((n : ℚ) - 10) * coeff (n - 8) G = 0 := by
  sorry

end OMA.S_oeis_a178520
