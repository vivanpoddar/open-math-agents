import OMAStatements.S_oeis_a116385
import Mathlib

namespace OMA.P116385

open OMA.S_oeis_a116385

/-- E i = C(2i+5, i+1). -/
def E (i : ℕ) : ℤ := ((2 * i + 5).choose (i + 1) : ℤ)

lemma E_rec (i : ℕ) : ((i : ℤ) + 2) * ((i : ℤ) + 5) * E (i + 1) = (2 * (i : ℤ) + 7) * (2 * (i : ℤ) + 6) * E i := by
  unfold E
  have h1 : (2 * i + 5 + 1) * (2 * i + 5).choose (i + 1) = (2 * i + 5 + 1).choose (i + 1 + 1) * (i + 1 + 1) :=
    Nat.add_one_mul_choose_eq (2 * i + 5) (i + 1)
  have h2 : (2 * i + 6).choose (i + 2) * (2 * i + 6 + 1) = (2 * i + 6 + 1).choose (i + 2) * (2 * i + 6 + 1 - (i + 2)) :=
    Nat.choose_mul_succ_eq (2 * i + 6) (i + 2)
  rw [show 2 * i + 6 + 1 - (i + 2) = i + 5 from by omega] at h2
  have h1' : (2 * (i : ℤ) + 6) * ((2 * i + 5).choose (i + 1) : ℤ) = ((2 * i + 6).choose (i + 2) : ℤ) * ((i : ℤ) + 2) := by
    exact_mod_cast h1
  have h2' : ((2 * i + 6).choose (i + 2) : ℤ) * (2 * (i : ℤ) + 7) = ((2 * i + 7).choose (i + 2) : ℤ) * ((i : ℤ) + 5) := by
    exact_mod_cast h2
  rw [show 2 * (i + 1) + 5 = 2 * i + 7 from by ring]
  linear_combination (-((i : ℤ) + 2)) * h2' - (2 * (i : ℤ) + 7) * h1'

lemma a_even (i : ℕ) : a (2 * i + 4) = E i := by
  unfold a besselCoeff E
  rw [if_pos (by omega), if_neg (by omega), if_pos (by omega),
    show (2 * i + 4 - 2) / 2 = i + 1 from by omega, show (2 * i + 4 - 4) / 2 = i from by omega,
    Nat.choose_succ_succ (2 * i + 4) i]
  push_cast
  ring

lemma a_odd (i : ℕ) : a (2 * i + 5) = 2 * E i := by
  unfold a besselCoeff E
  rw [if_neg (by omega), if_pos (by omega), if_neg (by omega),
    show (2 * i + 5 - 3) / 2 = i + 1 from by omega]
  ring

lemma a0 : a 0 = 0 := by decide
lemma a1 : a 1 = 0 := by decide
lemma a2 : a 2 = 1 := by decide
lemma a3 : a 3 = 2 := by decide
lemma a4 : a 4 = 5 := by decide
lemma a5 : a 5 = 10 := by decide
lemma a6 : a 6 = 21 := by decide
lemma a7 : a 7 = 42 := by decide

theorem main' : type_of% @OMA.S_oeis_a116385.main := by
  intro n hn
  rcases Nat.lt_or_ge n 8 with hlt | hge
  · interval_cases n <;> simp [a0, a1, a2, a3, a4, a5, a6, a7]
  · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · obtain ⟨i, rfl⟩ : ∃ i, k = i + 4 := ⟨k - 4, by omega⟩
      have r1 := E_rec (i + 1)
      have r0 := E_rec i
      rw [show 2 * (i + 4) = 2 * (i + 2) + 4 from by ring, a_even,
        show 2 * (i + 2) + 4 - 1 = 2 * (i + 1) + 5 from by omega, a_odd,
        show 2 * (i + 2) + 4 - 2 = 2 * (i + 1) + 4 from by omega, a_even,
        show 2 * (i + 2) + 4 - 3 = 2 * i + 5 from by omega, a_odd,
        show 2 * (i + 2) + 4 - 4 = 2 * i + 4 from by omega, a_even]
      have key : ((i : ℤ) + 3) * ((((2 * (i + 2) + 4 : ℕ) : ℤ) + 4) * E (i + 2) - 2 * (2 * E (i + 1))
          + (-7 * ((2 * (i + 2) + 4 : ℕ) : ℤ) - 8) * E (i + 1) + 6 * (2 * E i)
          + 12 * (((2 * (i + 2) + 4 : ℕ) : ℤ) - 2) * E i) = 0 := by
        push_cast at r1 r0 ⊢
        linear_combination 2 * r1 - 6 * r0
      have h3 : ((i : ℤ) + 3) ≠ 0 := by omega
      exact (mul_eq_zero.mp key).resolve_left h3
    · obtain ⟨i, rfl⟩ : ∃ i, k = i + 4 := ⟨k - 4, by omega⟩
      have r1 := E_rec (i + 1)
      have r0 := E_rec i
      rw [show 2 * (i + 4) + 1 = 2 * (i + 2) + 5 from by ring, a_odd,
        show 2 * (i + 2) + 5 - 1 = 2 * (i + 2) + 4 from by omega, a_even,
        show 2 * (i + 2) + 5 - 2 = 2 * (i + 1) + 5 from by omega, a_odd,
        show 2 * (i + 2) + 5 - 3 = 2 * (i + 1) + 4 from by omega, a_even,
        show 2 * (i + 2) + 5 - 4 = 2 * i + 5 from by omega, a_odd]
      have key : ((i : ℤ) + 3) * ((((2 * (i + 2) + 5 : ℕ) : ℤ) + 4) * (2 * E (i + 2)) - 2 * E (i + 2)
          + (-7 * ((2 * (i + 2) + 5 : ℕ) : ℤ) - 8) * (2 * E (i + 1)) + 6 * E (i + 1)
          + 12 * (((2 * (i + 2) + 5 : ℕ) : ℤ) - 2) * (2 * E i)) = 0 := by
        push_cast at r1 r0 ⊢
        linear_combination 4 * r1 - 12 * r0
      have h3 : ((i : ℤ) + 3) ≠ 0 := by omega
      exact (mul_eq_zero.mp key).resolve_left h3

end OMA.P116385

theorem OMA.solution : type_of% @OMA.S_oeis_a116385.main := OMA.P116385.main'
