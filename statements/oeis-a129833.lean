import Mathlib

/-!
# A129833: a(n) = Sum_{k = 0..n } binomial(n + 1, k + 1)*binomial(n, k)*k!.

Source: https://oeis.org/A129833
Credit: @vivanpoddar

The sequence (offset 0) begins 1, 3, 11, 52, 309, 2221, 18703, 180216, 1952457, 23466223, ...
(for example a(2) = 3*1*1 + 3*2*1 + 1*1*2 = 11).

The entry contains two conjectures (R. J. Mathar, Feb 28 2015):
  Conjecture: +(n+1)*a(n) -n*(2*n+5)*a(n-1) +(n-1)*(n^2+6*n+3)*a(n-2) -(n-2)*(3*n^2-2)*a(n-3)
  +(n-2)*(n-3)*(3*n-4)*a(n-4) -(n-4)*(n-3)^2*a(n-5) = 0.
  Conjecture: (n+1)*(n^2-4*n+2)*a(n) -n*(2*n^3-5*n^2-6*n+3)*a(n-1) +n*(n-1)*(n^3-2*n^2-2*n-2)*a(n-2)
  -(n-2)*(n^2-2*n-1)*(n-1)^2*a(n-3) = 0.
Both are stated here, each for the values of n for which all terms involved are terms of the sequence:
the first for n >= 5 and the second for n >= 3. Checks: the first at n = 5,
6*2221 - 75*309 + 232*52 - 219*11 + 66*3 - 4*1 = 0; the second at n = 3,
4*(-1)*52 - 3*(-6)*11 + 6*1*3 - 1*2*4*1 = 0.
-/

namespace OMA.S_oeis_a129833

/-- A129833: a(n) = Sum_{k=0..n} binomial(n+1,k+1)*binomial(n,k)*k!. -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), ((n + 1).choose (k + 1) : ℤ) * (n.choose k : ℤ) * (k.factorial : ℤ)

/-- Mathar's two conjectured recurrences for A129833: the one of order 5 for n ≥ 5 and the one of
order 3 for n ≥ 3. -/
theorem main :
    (∀ n : ℕ, 5 ≤ n →
      ((n : ℤ) + 1) * a n - (n : ℤ) * (2 * (n : ℤ) + 5) * a (n - 1)
        + ((n : ℤ) - 1) * ((n : ℤ) ^ 2 + 6 * (n : ℤ) + 3) * a (n - 2)
        - ((n : ℤ) - 2) * (3 * (n : ℤ) ^ 2 - 2) * a (n - 3)
        + ((n : ℤ) - 2) * ((n : ℤ) - 3) * (3 * (n : ℤ) - 4) * a (n - 4)
        - ((n : ℤ) - 4) * ((n : ℤ) - 3) ^ 2 * a (n - 5) = 0) ∧
    (∀ n : ℕ, 3 ≤ n →
      ((n : ℤ) + 1) * ((n : ℤ) ^ 2 - 4 * (n : ℤ) + 2) * a n
        - (n : ℤ) * (2 * (n : ℤ) ^ 3 - 5 * (n : ℤ) ^ 2 - 6 * (n : ℤ) + 3) * a (n - 1)
        + (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) ^ 3 - 2 * (n : ℤ) ^ 2 - 2 * (n : ℤ) - 2) * a (n - 2)
        - ((n : ℤ) - 2) * ((n : ℤ) ^ 2 - 2 * (n : ℤ) - 1) * ((n : ℤ) - 1) ^ 2 * a (n - 3) = 0) := by
  sorry

end OMA.S_oeis_a129833
