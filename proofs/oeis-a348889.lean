import OMAStatements.S_oeis_a348889
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a348889.main := by
  have h6 : (2 ^ 2 + 2 : ℕ).primeFactors = {2} ∪ {3} := by
    rw [show (2 ^ 2 + 2 : ℕ) = 2 * 3 by norm_num,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors Nat.prime_three]
  have h18 : (4 ^ 2 + 2 : ℕ).primeFactors = {2} ∪ {3} := by
    rw [show (4 ^ 2 + 2 : ℕ) = 2 * 3 ^ 2 by norm_num,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.Prime.primeFactors Nat.prime_two,
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three]
  have h486 : (22 ^ 2 + 2 : ℕ).primeFactors = {2} ∪ {3} := by
    rw [show (22 ^ 2 + 2 : ℕ) = 2 * 3 ^ 5 by norm_num,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.Prime.primeFactors Nat.prime_two,
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three]
  refine ⟨22, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [h6, h486]
  · rw [h18, h486]
