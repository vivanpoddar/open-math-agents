import Mathlib

/-!
# A110491: Expansion of e.g.f.: sqrt(1+2x)/sqrt(1-2x).

Source: https://oeis.org/A110491
Credit: @vivanpoddar

The sequence (offset 0) begins 1, 2, 4, 24, 144, 1440, 14400, 201600, 2822400, 50803200, ...;
a(n) = n! * [x^n] sqrt((1+2x)/(1-2x)).

The recurrence stated in the entry (R. J. Mathar, Sep 20 2012) reads
  D-finite with recurrence a(n) -2*a(n-1) -4*(n-1)*(n-2)*a(n-2)=0.
It is stated here for every n >= 2, the values of n for which all three terms are terms of the
sequence. Check at n = 2: 4 - 2*2 - 0*1 = 0; at n = 3: 24 - 2*4 - 8*2 = 0; at n = 4:
144 - 2*24 - 24*4 = 0.

Formalization. The exponential generating function Y = sqrt((1+2x)/(1-2x)) is the formal power series
over the rationals with Y^2*(1 - 2*X) = 1 + 2*X and constant term 1 (the constant term selects the
branch of the square root). a(n) = n! * [x^n] Y.
-/

namespace OMA.S_oeis_a110491

open PowerSeries

/-- Mathar's recurrence for A110491, a(n) = n! * [x^n] sqrt((1+2x)/(1-2x)), for n ≥ 2. -/
theorem main : ∀ Y : ℚ⟦X⟧, Y ^ 2 * (1 - 2 * X) = 1 + 2 * X → constantCoeff Y = 1 →
    ∀ n : ℕ, 2 ≤ n →
      (n.factorial : ℚ) * coeff n Y - 2 * ((n - 1).factorial : ℚ) * coeff (n - 1) Y
        - 4 * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n - 2).factorial : ℚ) * coeff (n - 2) Y = 0 := by
  sorry

end OMA.S_oeis_a110491
