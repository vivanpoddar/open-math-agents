import Mathlib

/-!
# A202856: Moments of the quadratic coefficient of the characteristic polynomial of a random matrix
in SU(2) X SU(2) (inside USp(4)).

Source: https://oeis.org/A202856
Credit: @vivanpoddar

The sequence (offset 0) begins 1, 2, 5, 14, 44, 152, 569, 2270, 9524, 41576, 187348, ...; the entry
gives the formula
  a(n) = Sum_{k=0..n} binomial(n, k)*2^(n-k)*c(k)^2, where c() = A126120().
Here A126120 is the sequence of Catalan numbers interleaved with zeros: c(2j) = Catalan(j) and
c(2j+1) = 0 (1, 0, 1, 0, 2, 0, 5, 0, 14, ...). For example a(4) = 16 + 6*4*1 + 1*1*4 = 44.

The conjecture (R. J. Mathar, Dec 04 2013) reads
  Conjecture: (n+2)^2*a(n) +2*(-3*n^2-5*n-1)*a(n-1) -4*(n-1)*(n-5)*a(n-2) +24*(n-1)*(n-2)*a(n-3)=0.
It is stated here for every n >= 3, the values of n for which all four terms are terms of the sequence.
Check at n = 3: 25*14 - 86*5 + 16*2 + 48*1 = 0; at n = 4: 36*44 - 138*14 + 12*5 + 144*2 = 0.
-/

namespace OMA.S_oeis_a202856

/-- A126120: the Catalan numbers interleaved with zeros, c(2j) = Catalan(j) and c(2j+1) = 0. -/
def c (k : ℕ) : ℤ := if k % 2 = 0 then (catalan (k / 2) : ℤ) else 0

/-- A202856 by the formula of the entry: a(n) = Sum_{k=0..n} binomial(n,k)*2^(n-k)*c(k)^2. -/
def a (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * 2 ^ (n - k) * c k ^ 2

/-- Mathar's conjectured recurrence for A202856, for n ≥ 3. -/
theorem main : ∀ n : ℕ, 3 ≤ n →
    ((n : ℤ) + 2) ^ 2 * a n + 2 * (-3 * (n : ℤ) ^ 2 - 5 * (n : ℤ) - 1) * a (n - 1)
      - 4 * ((n : ℤ) - 1) * ((n : ℤ) - 5) * a (n - 2)
      + 24 * ((n : ℤ) - 1) * ((n : ℤ) - 2) * a (n - 3) = 0 := by
  sorry

end OMA.S_oeis_a202856
