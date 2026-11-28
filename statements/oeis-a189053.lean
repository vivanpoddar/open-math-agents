import Mathlib

/-!
# A189053: Expansion of d/dx log(1/(1-x/sqrt(1-4*x^2))).

Source: https://oeis.org/A189053
Credit: @vivanpoddar

The sequence (offset 0) begins 1, 1, 7, 9, 41, 61, 225, 369, 1195, 2101, 6227, ...; a(n) is the
coefficient of x^n in the series of the name.

The conjecture (R. J. Mathar, Jun 14 2016) reads
  Conjecture: n*a(n) +(n-1)*a(n-1) +(-13*n+12)*a(n-2) +(-13*n+25)*a(n-3) +4*(14*n-27) *a(n-4)
  +4*(14*n-41)*a(n-5) +80*(-n+3)*a(n-6) +80*(-n+4)*a(n-7)=0.
It is stated here for every n >= 7, the values of n for which a(n), ..., a(n-7) are terms of the
sequence. Check at n = 7: 7*369 + 6*225 - 79*61 - 66*41 + 284*9 + 228*7 - 320*1 - 240*1 = 0.

Formalization. S is the formal power series over the rationals with S^2 = 1 - 4*X^2 and constant
term 1 (the constant term selects the square root), and U = x/sqrt(1-4*x^2) is characterized by
U*S = X. For a power series U with constant term 0, d/dx log(1/(1-U)) = U'/(1-U); accordingly the
generating function G is characterized by G*(1 - U) = U', where U' is the formal derivative of U
(1 - U has constant term 1, so G is determined). a(n) is the coefficient of X^n in G.
-/

namespace OMA.S_oeis_a189053

open PowerSeries

/-- Mathar's conjectured recurrence for the coefficients of d/dx log(1/(1-x/sqrt(1-4*x^2))),
for n ≥ 7. -/
theorem main : ∀ S U G : ℚ⟦X⟧, S ^ 2 = 1 - 4 * X ^ 2 →
    coeff 0 S = 1 →
    U * S = X →
    G * (1 - U) = derivative ℚ U →
    ∀ n : ℕ, 7 ≤ n →
      (n : ℚ) * coeff n G + ((n : ℚ) - 1) * coeff (n - 1) G
        + (-13 * (n : ℚ) + 12) * coeff (n - 2) G + (-13 * (n : ℚ) + 25) * coeff (n - 3) G
        + 4 * (14 * (n : ℚ) - 27) * coeff (n - 4) G + 4 * (14 * (n : ℚ) - 41) * coeff (n - 5) G
        + 80 * (-(n : ℚ) + 3) * coeff (n - 6) G + 80 * (-(n : ℚ) + 4) * coeff (n - 7) G = 0 := by
  sorry

end OMA.S_oeis_a189053
