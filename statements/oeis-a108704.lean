import Mathlib

/-!
# A108704: Number of partitions of 112233...nn into n pairs.

Source: https://oeis.org/A108704
Credit: @vivanpoddar

The sequence (offset 0) begins 1, 1, 4, 18, 126, 1110, 12120, 156660, 2341500, 39701340, ...; the entry
gives the exponential generating function
  E.g.f.: exp(x*x/2)/sqrt(1-2*x).

The conjecture (R. J. Mathar, Jun 08 2016) reads
  Conjecture: a(n)-(2*n-1)*a(n-1)-(n-1)*a(n-2)+2*(n-1)*(n-2)*a(n-3)=0.
It is stated here for every n >= 3, the values of n for which all four terms are terms of the sequence.
Check at n = 3: 18 - 5*4 - 2*1 + 4*1 = 0; at n = 4: 126 - 7*18 - 3*4 + 12*1 = 0.

Formalization. E is the formal power series exp(x^2/2) over the rationals, obtained by substituting
(1/2)*X^2 into the exponential series. The factor 1/sqrt(1 - 2*x) is the formal power series R with
R^2*(1 - 2*X) = 1 and constant term 1 (the constant term selects the branch of the square root). The
exponential generating function is E*R, and a(n) = n! * [x^n] (E*R).
-/

namespace OMA.S_oeis_a108704

open PowerSeries

/-- The formal power series exp(x^2/2). -/
noncomputable def E : ℚ⟦X⟧ := (exp ℚ).subst (C (1 / 2 : ℚ) * X ^ 2 : ℚ⟦X⟧)

/-- Mathar's conjectured recurrence for A108704, a(n) = n! * [x^n] exp(x^2/2)/sqrt(1 - 2*x),
for n ≥ 3. -/
theorem main : ∀ R : ℚ⟦X⟧, R ^ 2 * (1 - 2 * X) = 1 → constantCoeff R = 1 →
    ∀ n : ℕ, 3 ≤ n →
      (n.factorial : ℚ) * coeff n (E * R)
        - (2 * (n : ℚ) - 1) * ((n - 1).factorial : ℚ) * coeff (n - 1) (E * R)
        - ((n : ℚ) - 1) * ((n - 2).factorial : ℚ) * coeff (n - 2) (E * R)
        + 2 * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n - 3).factorial : ℚ) * coeff (n - 3) (E * R) = 0 := by
  sorry

end OMA.S_oeis_a108704
