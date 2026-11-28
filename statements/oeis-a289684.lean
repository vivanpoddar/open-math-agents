import Mathlib

/-!
# A289684: Mixing moments for the waiting time in an M/G/1 waiting queue.

Source: https://oeis.org/A289684
Credit: @vivanpoddar

The sequence (offset 0) begins 1, 2, 9, 42, 199, 950, 4554, 21884, 105323, 507398, ...; the entry gives
the generating function
  G.f.: 1/(2-A000108(x)^2), where A000108(x) is the generating function of the Catalan Numbers.

The conjecture in the entry reads
  Conjecture: n*a(n) + 2*(-4*n+3)*a(n-1) + 12*(n-2)*a(n-2) + 8*(2*n-3)*a(n-3) = 0.
At n = 3 the relation fails: 3*42 - 18*9 + 12*2 + 24*1 = 12. It holds from n = 4 on
(n = 4: 4*199 - 26*42 + 24*9 + 40*2 = 0; n = 5: 5*950 - 34*199 + 36*42 + 56*9 = 0), and it is stated
here for n >= 4 (a later comment in the entry reports a verification for n >= 4 from a differential
equation for the generating function).

Formalization. S is the formal power series over the rationals with S^2 = 1 - 4*X and constant term 1
(the constant term selects the branch of the square root), so that the Catalan generating function is
C = (1 - S)/(2*X). Clearing denominators in G = 1/(2 - C^2) gives
(8*X^2 - (1 - S)^2)*G = 4*X^2; since 1 - S = 2*X*C, the factor 8*X^2 - (1 - S)^2 equals
4*X^2*(2 - C^2), where 2 - C^2 has constant term 1, so G is determined by this relation. a(n) is the
coefficient of X^n in G.
-/

namespace OMA.S_oeis_a289684

open PowerSeries

/-- The conjectured recurrence for A289684 (g.f. 1/(2 - C(x)^2), C the Catalan g.f.), for n ≥ 4. -/
theorem main : ∀ S G : ℚ⟦X⟧, S ^ 2 = 1 - 4 * X →
    coeff 0 S = 1 →
    (8 * X ^ 2 - (1 - S) ^ 2) * G = 4 * X ^ 2 →
    ∀ n : ℕ, 4 ≤ n →
      (n : ℚ) * coeff n G + 2 * (-4 * (n : ℚ) + 3) * coeff (n - 1) G
        + 12 * ((n : ℚ) - 2) * coeff (n - 2) G + 8 * (2 * (n : ℚ) - 3) * coeff (n - 3) G = 0 := by
  sorry

end OMA.S_oeis_a289684
