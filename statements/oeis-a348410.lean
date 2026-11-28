import Mathlib

/-!
# A348410: Number of nonnegative integer solutions to n = Sum_{i=1..n} (a_i + b_i), with b_i even.

Source: https://oeis.org/A348410
Credit: @vivanpoddar

The sequence (offset 0) begins 1, 1, 5, 19, 85, 376, 1715, 7890, 36693, 171820, 809380, ...

Each pair (a_i, b_i) with b_i even contributes the generating function 1/((1-x)*(1-x^2)), so that the
number of solutions is the coefficient of x^n in (1/((1-x)*(1-x^2)))^n; the entry records this as
  a(n) = [x^n] ( (1 - x)*(1 - x^2) )^(-n). - Peter Bala, Feb 21 2022

The conjecture (R. J. Mathar, Oct 19 2021) reads
  Conjecture: D-finite with recurrence +7168*n*(2*n-1)*(n-1)*a(n) -64*(n-1)*(1759*n^2-5294*n+5112)*a(n-1)
  +12*(7561*n^3-75690*n^2+165271*n-101070)*a(n-2) +5*(110593*n^3-743946*n^2+1659971*n-1232778)*a(n-3)
  +2680*(4*n-15)*(2*n-7)*(4*n-13)*a(n-4)=0.
At n = 4 the relation fails for the terms of the entry: the left-hand side equals 2010. It holds
from n = 5 on, and it is stated here for n >= 5.
Check at n = 5: 1290240*376 - 5789952*85 - 2662080*19 + 11462760*5 + 281400*1 = 0.

Formalization. a(n) is the coefficient of X^n in the n-th power of the inverse of the formal power
series (1 - X)*(1 - X^2) over the rationals (a rational number, which is in fact an integer).
-/

namespace OMA.S_oeis_a348410

open PowerSeries

/-- A348410: a(n) = [x^n] ((1 - x)*(1 - x^2))^(-n). -/
noncomputable def a (n : ℕ) : ℚ := coeff n ((((1 - X) * (1 - X ^ 2) : ℚ⟦X⟧)⁻¹) ^ n)

/-- Mathar's conjectured recurrence for A348410, for n ≥ 5. -/
theorem main : ∀ n : ℕ, 5 ≤ n →
    7168 * (n : ℚ) * (2 * (n : ℚ) - 1) * ((n : ℚ) - 1) * a n
      - 64 * ((n : ℚ) - 1) * (1759 * (n : ℚ) ^ 2 - 5294 * (n : ℚ) + 5112) * a (n - 1)
      + 12 * (7561 * (n : ℚ) ^ 3 - 75690 * (n : ℚ) ^ 2 + 165271 * (n : ℚ) - 101070) * a (n - 2)
      + 5 * (110593 * (n : ℚ) ^ 3 - 743946 * (n : ℚ) ^ 2 + 1659971 * (n : ℚ) - 1232778) * a (n - 3)
      + 2680 * (4 * (n : ℚ) - 15) * (2 * (n : ℚ) - 7) * (4 * (n : ℚ) - 13) * a (n - 4) = 0 := by
  sorry

end OMA.S_oeis_a348410
