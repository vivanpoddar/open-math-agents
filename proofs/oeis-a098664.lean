import OMAStatements.S_oeis_a098664
import Mathlib

open OMA.S_oeis_a098664

namespace OMA.P

/-- central binomial coefficient as a rational quotient of factorials -/
noncomputable def c (m : ℕ) : ℚ := ((2 * m).factorial : ℚ) / ((m.factorial : ℚ) ^ 2)

lemma c_succ (m : ℕ) : c (m + 1) = c m * (2 * (2 * (m : ℚ) + 1)) / ((m : ℚ) + 1) := by
  unfold c
  have h1 : (2 * (m + 1)).factorial = (2 * m + 2) * ((2 * m + 1) * (2 * m).factorial) := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
  have h2 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
  rw [h1, h2]
  have hm : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp

lemma a_even (m : ℕ) : a (2 * m) = 4 ^ m * c m := by
  have he : Even (2 * m) := even_two_mul m
  have ho : ¬ Odd (2 * m) := by simp
  unfold a i0 i1 c
  rw [if_pos he, if_neg ho]
  have hd : 2 * m / 2 = m := by omega
  rw [hd, pow_mul]
  have hm : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  field_simp
  ring

lemma a_odd (m : ℕ) : a (2 * m + 1) = 4 ^ m * c m * (2 * (m : ℚ) + 1) / ((m : ℚ) + 1) := by
  have ho : Odd (2 * m + 1) := odd_two_mul_add_one m
  have he : ¬ Even (2 * m + 1) := by simp
  unfold a i0 i1 c
  rw [if_neg he, if_pos ho]
  have hd : (2 * m + 1 - 1) / 2 = m := by omega
  have hd2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  rw [hd, hd2, pow_succ, pow_mul, Nat.factorial_succ (2 * m), Nat.factorial_succ m]
  have hm : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

end OMA.P

open OMA.P in
theorem OMA.solution : type_of% @OMA.S_oeis_a098664.main := by
  intro n hn
  have hm1 : ∀ m : ℕ, (m : ℚ) + 1 ≠ 0 := fun m => by positivity
  have hm2 : ∀ m : ℕ, (m : ℚ) + 2 ≠ 0 := fun m => by positivity
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have e0 : 2 * (m + 2) - 1 = 2 * (m + 1) + 1 := by omega
    have e1 : 2 * (m + 2) - 2 = 2 * (m + 1) := by omega
    have e2 : 2 * (m + 2) - 3 = 2 * m + 1 := by omega
    rw [e0, e1, e2, a_even, a_odd, a_even, a_odd, c_succ (m + 1), c_succ m]
    have := hm1 m; have := hm2 m
    have h3 : ((m + 1 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have e0 : 2 * (m + 1) + 1 - 1 = 2 * (m + 1) := by omega
    have e1 : 2 * (m + 1) + 1 - 2 = 2 * m + 1 := by omega
    have e2 : 2 * (m + 1) + 1 - 3 = 2 * m := by omega
    rw [e0, e1, e2, a_odd, a_even, a_odd, a_even, c_succ m]
    have := hm1 m; have := hm2 m
    have h3 : ((m + 1 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
