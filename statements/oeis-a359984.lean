import Mathlib

/-!
# A359984: Number of non-crossing antichain covers of {1,...,n} without singletons.

Source: https://oeis.org/A359984
Credit: @vivanpoddar

The sequence (offset 0) begins 1, 0, 1, 5, 40, 372, 3815, 41652, 474980, 5591912, 67454545, 829438722,
...; the entry gives the generating function
  G.f.: 1 + x^2*F(x)^2 - 3*x^3*F(x)^3 where F(x) satisfies
  F(x) = 1 + (4*x + x^2)*F(x)^2 - 3*x^2*(1 + x)*F(x)^3 = 1 +4*x +30*x^2 +273*x^3 +2770*x^4 +30059*x^5+....

The conjecture (R. J. Mathar, Mar 10 2023) reads
  Conjecture D-finite with recurrence 8*n*(n-1)*a(n) -4*(n-1)*(56*n-145)*a(n-1)
  +4*(101*n^2-682*n+996)*a(n-2) +2*(6200*n^2-47903*n+88131)*a(n-3)
  +2*(26985*n^2-234056*n+491978)*a(n-4) +2*(62749*n^2-628865*n+1584314)*a(n-5)
  +(n-5)*(121577*n-667756)*a(n-6) +38285*(n-5)*(n-6)*a(n-7)=0.
It is stated here for every n >= 7. These are the values of n for which all 8 terms involved are terms
of the sequence.
Check at n = 7: 336*41652 - 5928*3815 + 4684*372 + 113220*40 + 351702*5 + 513920*1 + 366566*0 +
76570*1 = 0.

Formalization. T is the formal power series F of the entry: the solution of
T = 1 + (4*X + X^2)*T^2 - 3*X^2*(1 + X)*T^3 (this fixed-point equation determines a power series, with
constant term 1, coefficient by coefficient; the hypothesis on the constant term is redundant and kept
for readability). The generating function is G = 1 + X^2*T^2 - 3*X^3*T^3, and a(n) is the coefficient of
X^n in G.
-/

namespace OMA.S_oeis_a359984

open PowerSeries

/-- The conjectured recurrence for A359984, for n ≥ 7. -/
theorem main : ∀ T G : ℚ⟦X⟧, T = 1 + (4 * X + X ^ 2) * T ^ 2 - 3 * X ^ 2 * (1 + X) * T ^ 3 →
    coeff 0 T = 1 →
    G = 1 + X ^ 2 * T ^ 2 - 3 * X ^ 3 * T ^ 3 →
    ∀ n : ℕ, 7 ≤ n →
      8 * (n : ℚ) * ((n : ℚ) - 1) * coeff n G
        - 4 * ((n : ℚ) - 1) * (56 * (n : ℚ) - 145) * coeff (n - 1) G
        + 4 * (101 * (n : ℚ) ^ 2 - 682 * (n : ℚ) + 996) * coeff (n - 2) G
        + 2 * (6200 * (n : ℚ) ^ 2 - 47903 * (n : ℚ) + 88131) * coeff (n - 3) G
        + 2 * (26985 * (n : ℚ) ^ 2 - 234056 * (n : ℚ) + 491978) * coeff (n - 4) G
        + 2 * (62749 * (n : ℚ) ^ 2 - 628865 * (n : ℚ) + 1584314) * coeff (n - 5) G
        + ((n : ℚ) - 5) * (121577 * (n : ℚ) - 667756) * coeff (n - 6) G
        + 38285 * ((n : ℚ) - 5) * ((n : ℚ) - 6) * coeff (n - 7) G = 0 := by
  sorry

end OMA.S_oeis_a359984
