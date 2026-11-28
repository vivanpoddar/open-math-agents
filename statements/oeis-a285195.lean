import Mathlib

/-!
# A285195: G.f.: 2C(x)/(3-sqrt(1-4xC(x))) where C = g.f. for A000108.

Source: https://oeis.org/A285195
Credit: @vivanpoddar

The sequence (offset 0) begins 1, 0, 0, -1, -6, -30, -142, -660, -3054, -14154, -65886, -308442, ...;
a(n) is the coefficient of x^n in the generating function of the name.

The conjecture (R. J. Mathar, Jan 25 2020) reads
  Conjecture D-finite with recurrence: +126*n*(n-1)*(n+1)*a(n) -3*n*(n-1)*(691*n-1037)*a(n-1)
  +(n-1)*(12023*n^2-48049*n+47736)*a(n-2) +2*(-12889*n^3+93970*n^2-221427*n+169506)*a(n-3)
  +4*(-248*n^3+12718*n^2-88433*n+160113)*a(n-4) +16*(2918*n^3-41574*n^2+198532*n-317121)*a(n-5)
  +240*(4*n-19)*(2*n-9)*(4*n-21)*a(n-6)=0
It involves a(n-6) and the offset is 0, so it is stated for n >= 6 (the polynomial coefficients are
written out in expanded form below).

Formalization. T is the formal power series over the rationals with T^2 = 1 - 4*X and constant term 1, that is
T = sqrt(1 - 4x), so that the Catalan generating function is C = (1 - T)/(2x) and 1 - 4x*C = 2*T - 1;
W is the formal power series with W^2 = 2*T - 1 and constant term 1, that is W = sqrt(1 - 4x*C(x)) (the
constant terms select the branches of the square roots). The generating function G = 2*C/(3 - W) is
characterized by the relation obtained by clearing the denominators, X*(3 - W)*G = 1 - T; the factor
X*(3 - W) is a nonzero power series, so G is determined by this relation.
a(n) is the coefficient of X^n in G.
-/

namespace OMA.S_oeis_a285195

open PowerSeries

/-- Mathar's conjectured recurrence for the coefficients of the g.f. of A285195, for n ≥ 6. -/
theorem main : ∀ T W G : ℚ⟦X⟧, T ^ 2 = 1 - 4 * X →
    coeff 0 T = 1 →
    W ^ 2 = 2 * T - 1 →
    coeff 0 W = 1 →
    X * (3 - W) * G = 1 - T →
    ∀ n : ℕ, 6 ≤ n →
      (126 * (n : ℚ) ^ 3 - 126 * (n : ℚ)) * coeff n G
        + (-2073 * (n : ℚ) ^ 3 + 5184 * (n : ℚ) ^ 2 - 3111 * (n : ℚ)) * coeff (n - 1) G
        + (12023 * (n : ℚ) ^ 3 - 60072 * (n : ℚ) ^ 2 + 95785 * (n : ℚ) - 47736) * coeff (n - 2) G
        + (-25778 * (n : ℚ) ^ 3 + 187940 * (n : ℚ) ^ 2 - 442854 * (n : ℚ) + 339012) * coeff (n - 3) G
        + (-992 * (n : ℚ) ^ 3 + 50872 * (n : ℚ) ^ 2 - 353732 * (n : ℚ) + 640452) * coeff (n - 4) G
        + (46688 * (n : ℚ) ^ 3 - 665184 * (n : ℚ) ^ 2 + 3176512 * (n : ℚ) - 5073936) * coeff (n - 5) G
        + (7680 * (n : ℚ) ^ 3 - 111360 * (n : ℚ) ^ 2 + 537120 * (n : ℚ) - 861840) * coeff (n - 6) G = 0 := by
  sorry

end OMA.S_oeis_a285195
