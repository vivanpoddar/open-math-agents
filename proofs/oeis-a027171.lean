import OMAStatements.S_oeis_a027171
import Mathlib

namespace OMA.P027171

open OMA.S_oeis_a027171

/-- The central binomial coefficients as integers. -/
def c (n : ℕ) : ℤ := (Nat.centralBinom n : ℤ)

lemma c_rec (n : ℕ) : ((n : ℤ) + 1) * c (n + 1) = (4 * (n : ℤ) + 2) * c n := by
  unfold c
  have h := Nat.succ_mul_centralBinom_succ n
  have h' : ((n : ℤ) + 1) * (Nat.centralBinom (n + 1) : ℤ) = 2 * (2 * (n : ℤ) + 1) * (Nat.centralBinom n : ℤ) := by
    exact_mod_cast h
  linear_combination h'

lemma t00 : t 0 0 = 5 := by decide

/-- Closed form: a(n) = 2 C(2n+2, n+1) + C(2n, n) - 4. -/
lemma a_closed (n : ℕ) : a n = 2 * c (n + 1) + c n - 4 := by
  unfold a T
  rw [t00]
  unfold t c
  have h1 : (2 * n + 2).choose (n + 1) = (2 * n + 1).choose n + (2 * n + 1).choose (n + 1) :=
    Nat.choose_succ_succ (2 * n + 1) n
  have h2 : Nat.centralBinom (n + 1) = (2 * n + 2).choose (n + 1) := by
    rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (n + 1) = 2 * n + 2 from by ring]
  have h3 : Nat.centralBinom n = (2 * n).choose n := by
    rw [Nat.centralBinom_eq_two_mul_choose]
  rw [h2, h3]
  push_cast [h1]
  ring

end OMA.P027171

theorem OMA.solution : type_of% @OMA.S_oeis_a027171.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have e1 : m + 2 - 1 = m + 1 := by omega
  have e2 : m + 2 - 2 = m := by omega
  rw [e1, e2, OMA.P027171.a_closed, OMA.P027171.a_closed, OMA.P027171.a_closed]
  have r1 := OMA.P027171.c_rec (m + 2)
  have r2 := OMA.P027171.c_rec (m + 1)
  have r3 := OMA.P027171.c_rec m
  push_cast at r1 r2 r3 ⊢
  linear_combination 4 * r1 + 4 * r2 + r3
