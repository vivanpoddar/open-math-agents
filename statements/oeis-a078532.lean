import Mathlib

/-!
# A078532: Coefficients of power series that satisfies A(x)^3 - 9*x*A(x)^4 = 1, A(0)=1.

Source: https://oeis.org/A078532
Credit: @vivanpoddar

The sequence (offset 0) begins 1, 3, 27, 315, 4158, 59049, 880308, 13586859, 215233605, 3479417370,
57168561996, 951892141473, ...; by its name the sequence is defined by
  Coefficients of power series that satisfies A(x)^3 - 9*x*A(x)^4 = 1, A(0)=1.

The recurrence stated in the entry (R. J. Mathar, Mar 24 2023) reads
  D-finite with recurrence n*(n-1)*(n+1)*a(n) -216*(4*n-5)*(2*n-1)*(4*n-11)*a(n-3)=0.
It is stated here for every n >= 3. These are the values of n for which all 2 terms involved are terms
of the sequence.
Check at n = 3: 24*315 - 7560*1 = 0.

Formalization. G is the formal power series A(x) of the name: the solution of
G^3 - 9*X*G^4 = 1 with constant term 1 (over the rationals the constant term c of a solution satisfies
c^3 = 1, hence c = 1, and the equation then determines the series coefficient by coefficient). a(n) is
the coefficient of X^n in G.
-/

namespace OMA.S_oeis_a078532

open PowerSeries

/-- The conjectured recurrence for A078532, for n ≥ 3. -/
theorem main : ∀ G : ℚ⟦X⟧, coeff 0 G = 1 →
    G ^ 3 - 9 * X * G ^ 4 = 1 →
    ∀ n : ℕ, 3 ≤ n →
      (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) + 1) * coeff n G
        - 216 * (4 * (n : ℚ) - 5) * (2 * (n : ℚ) - 1) * (4 * (n : ℚ) - 11) * coeff (n - 3) G = 0 := by
  sorry

end OMA.S_oeis_a078532
