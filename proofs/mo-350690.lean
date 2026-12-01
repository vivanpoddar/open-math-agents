import OMAStatements.S_mo_350690
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_350690.main := by
  intro n hn x h
  have h2 := hasDerivAt_pow n x
  have e : (n : ℝ) * x ^ (n - 1) = 0 := (h.unique h2).symm
  have hx : x = 0 := by
    rcases mul_eq_zero.mp e with h3 | h3
    · exfalso
      have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      exact this h3
    · exact pow_eq_zero_iff (show n - 1 ≠ 0 by omega) |>.mp h3
  subst hx
  exact zero_pow (by omega)
