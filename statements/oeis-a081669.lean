import Mathlib

/-!
# A081669: Expansion of exp(2x)+exp(x)BesselI_0(2x).

Source: https://oeis.org/A081669
Credit: @vivanpoddar

The sequence (offset 0) begins 1, 3, 7, 15, 35, 83, 205, 521, 1363, 3651, 9977, 27701, ...; the entry
specifies the exponential generating function
  E.g.f. exp(2x) - exp(0) + exp(x)BesselI_0(2x).
Since BesselI_0(2x) = Sum_{k>=0} x^(2k)/(k!)^2, the coefficient of x^n/n! in exp(x)*BesselI_0(2x) is
Sum_{k} binomial(n,2k)*binomial(2k,k) (the central trinomial coefficient A002426(n)), so that
a(0) = 1 and a(n) = 2^n + Sum_{k} binomial(n,2k)*binomial(2k,k) for n >= 1
(a(1) = 2 + 1, a(2) = 4 + 3, a(3) = 8 + 7, a(4) = 16 + 19, a(5) = 32 + 51).

The conjecture (R. J. Mathar, Nov 24 2012) reads
  Conjecture: n*a(n) +(-6*n+5)*a(n-1) +(9*n-17)*a(n-2) +4*(n-1)*a(n-3) +12*(-n+3)*a(n-4)=0.
At n = 4 the relation fails for the terms of the entry (a(0) = 1):
4*35 - 19*15 + 19*7 + 12*3 - 12*1 = 12. It holds from n = 5 on
(n = 5: 5*83 - 25*35 + 28*15 + 16*7 - 24*3 = 0; n = 6: 6*205 - 31*83 + 37*35 + 20*15 - 36*7 = 0),
and it is stated here for n >= 5.
-/

namespace OMA.S_oeis_a081669

/-- A081669: a(0) = 1 and a(n) = 2^n + Sum_k binomial(n,2k)*binomial(2k,k) for n ≥ 1, the coefficient
of x^n/n! in exp(2x) - 1 + exp(x)*BesselI_0(2x). -/
def a (n : ℕ) : ℤ :=
  if n = 0 then 1
  else 2 ^ n + ∑ k ∈ Finset.range (n + 1), (n.choose (2 * k) : ℤ) * ((2 * k).choose k : ℤ)

/-- Mathar's conjectured recurrence for A081669, for n ≥ 5. -/
theorem main : ∀ n : ℕ, 5 ≤ n →
    (n : ℤ) * a n + (-6 * (n : ℤ) + 5) * a (n - 1) + (9 * (n : ℤ) - 17) * a (n - 2)
      + 4 * ((n : ℤ) - 1) * a (n - 3) + 12 * (-(n : ℤ) + 3) * a (n - 4) = 0 := by
  sorry

end OMA.S_oeis_a081669
