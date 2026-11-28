import Mathlib

/-!
# A025166: Expansion of e.g.f. -exp(-x/(1-2*x))/(1-2*x).

Source: https://oeis.org/A025166
Credit: @vivanpoddar

The sequence (offset 0) begins -1, -1, -1, 7, 127, 1711, 23231, 334391, 5144063, ...; it is the
expansion of the exponential generating function -exp(-x/(1-2*x))/(1-2*x), that is
a(n) = n! * [x^n] E(x).

The conjecture (R. J. Mathar, Feb 05 2013) reads
  Conjecture: a(n) + (-4*n+3)*a(n-1) + 4*(n-1)^2*a(n-2) = 0.
It is stated here for every n >= 2, the values of n for which a(n), a(n-1) and a(n-2) are terms of the
sequence. Check at n = 2: -1 + (-5)*(-1) + 4*(-1) = 0; at n = 3: 7 + (-9)*(-1) + 16*(-1) = 0.

Formalization. In the ring of formal power series over the rationals, 1/(1-2x) is the inverse of
1 - 2*X, f = -X/(1 - 2*X) has constant term 0, exp(f) is Mathlib's substitution of f into the
exponential series, and E = -(1 - 2*X)^(-1) * exp(f). The values a(n) = n! * [x^n] E are rationals in
this encoding (they are integers in the entry).
-/

namespace OMA.S_oeis_a025166

open PowerSeries

/-- The inner series f(x) = -x/(1-2*x). -/
noncomputable def f : ℚ⟦X⟧ := -(X * (1 - 2 * X)⁻¹)

/-- The exponential generating function -exp(-x/(1-2*x))/(1-2*x). -/
noncomputable def E : ℚ⟦X⟧ := -((1 - 2 * X)⁻¹ * (exp ℚ).subst f)

/-- A025166(n) = n! * [x^n] (-exp(-x/(1-2*x))/(1-2*x)). -/
noncomputable def a (n : ℕ) : ℚ := (n.factorial : ℚ) * coeff n E

/-- Mathar's conjectured recurrence for A025166, for n ≥ 2. -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    a n + (-4 * (n : ℚ) + 3) * a (n - 1) + 4 * ((n : ℚ) - 1) ^ 2 * a (n - 2) = 0 := by
  sorry

end OMA.S_oeis_a025166
