import OMAStatements.S_mse_3626667
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3626667.main := by
  intro q k n i hq hqn hprod hdiv hk
  subst hk
  have hs : ArithmeticFunction.sigma 1 (q ^ 1) = q + 1 := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hq]
    simp [Finset.sum_range_succ]; ring
  rw [hs] at hprod hdiv
  have hi : i ≤ q + 1 := Nat.le_of_dvd (by omega) hdiv
  have hn : q + 1 ≤ n := hqn
  nlinarith [Nat.mul_le_mul hn hn, Nat.mul_le_mul_right (q + 1) hi]
