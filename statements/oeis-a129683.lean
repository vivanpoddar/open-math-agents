import Mathlib

/-!
# A129683: Expansion of (1/(1-2x))*exp(2x/(1-2x)).

Source: https://oeis.org/A129683
Credit: @vivanpoddar

The sequence (offset 0) begins 1, 4, 28, 272, 3344, 49472, 852928, 16758016, ...; it is the expansion
of the exponential generating function (1/(1-2x))*exp(2x/(1-2x)), that is a(n) = n! * [x^n] E(x).

The conjecture (R. J. Mathar, Nov 14 2011) reads
  Conjecture: a(n) -4*n*a(n-1) +4*(n-1)^2*a(n-2)=0.
It is stated here for every n >= 2, the values of n for which a(n), a(n-1) and a(n-2) are terms of the
sequence. Check at n = 2: 28 - 8*4 + 4*1 = 0; at n = 3: 272 - 12*28 + 16*4 = 0.

Formalization. In the ring of formal power series over the rationals, 1/(1-2x) is the inverse of
1 - 2*X, f = 2*X/(1 - 2*X) has constant term 0, exp(f) is Mathlib's substitution of f into the
exponential series, and E = (1 - 2*X)^(-1) * exp(f). The values a(n) = n! * [x^n] E are rationals in
this encoding (they are integers in the entry).
-/

namespace OMA.S_oeis_a129683

open PowerSeries

/-- The inner series f(x) = 2*x/(1-2*x). -/
noncomputable def f : ℚ⟦X⟧ := 2 * X * (1 - 2 * X)⁻¹

/-- The exponential generating function (1/(1-2x))*exp(2x/(1-2x)). -/
noncomputable def E : ℚ⟦X⟧ := (1 - 2 * X)⁻¹ * (exp ℚ).subst f

/-- A129683(n) = n! * [x^n] (1/(1-2x))*exp(2x/(1-2x)). -/
noncomputable def a (n : ℕ) : ℚ := (n.factorial : ℚ) * coeff n E

/-- Mathar's conjectured recurrence for A129683, for n ≥ 2. -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    a n - 4 * (n : ℚ) * a (n - 1) + 4 * ((n : ℚ) - 1) ^ 2 * a (n - 2) = 0 := by
  sorry

end OMA.S_oeis_a129683
