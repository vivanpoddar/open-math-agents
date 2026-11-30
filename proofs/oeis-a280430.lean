import OMAStatements.S_oeis_a280430
import Mathlib

open OMA.S_oeis_a280430 in
theorem OMA.solution : type_of% @OMA.S_oeis_a280430.main := by
  intro j
  rcases Nat.lt_or_ge j 16 with hj | hj
  · interval_cases j <;> decide +kernel
  have haux : ∀ t c e A B C D : ℕ, 2 * (3 * t + c) / 3 = 2 * t + e →
      Nat.fib (e + 2) = A → Nat.fib (e + 3) = B → Nat.fib (e + 1) = C → Nat.fib (e + 2) = D →
      a (3 * t + c) = (((3 * t + c : ℕ) : ℤ) - 1) * ((Nat.fib (2 * t) : ℤ) * A + (Nat.fib (2 * t + 1) : ℤ) * B)
        - 2 * ((Nat.fib (2 * t) : ℤ) * C + (Nat.fib (2 * t + 1) : ℤ) * D) + 2 * ((2 * t + e : ℕ) : ℤ) + 6 := by
    intro t c e A B C D h hA hB hC hD
    subst hA hB hC hD
    unfold a fibAt idx
    rw [h, show 2 * t + e + 3 = 2 * t + (e + 2) + 1 by ring, show 2 * t + e + 2 = 2 * t + (e + 1) + 1 by ring,
      Nat.fib_add (2 * t) (e + 2), Nat.fib_add (2 * t) (e + 1)]
    push_cast; ring
  have hnum : numerator j = 0 := by
    unfold numerator; rw [List.getElem?_eq_none (by simp; omega)]; rfl
  rw [hnum, Finset.sum_congr rfl (fun i hi => by rw [if_pos (by simp at hi; omega)])]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, denominator]
  norm_num
  obtain ⟨t, s, hs, rfl⟩ : ∃ t s, s < 3 ∧ j = 3 * t + (16 + s) := ⟨(j - 16) / 3, (j - 16) % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases s
  · 
    rw [show 3 * t + (16 + 0) - 1 = 3 * t + 15 by omega, haux t 15 10 144 233 89 144 (by omega) (by decide) (by decide) (by decide) (by decide)]
    rw [show 3 * t + (16 + 0) - 3 = 3 * t + 13 by omega, haux t 13 8 55 89 34 55 (by omega) (by decide) (by decide) (by decide) (by decide)]
    rw [show 3 * t + (16 + 0) - 4 = 3 * t + 12 by omega, haux t 12 8 55 89 34 55 (by omega) (by decide) (by decide) (by decide) (by decide)]
    rw [show 3 * t + (16 + 0) - 6 = 3 * t + 10 by omega, haux t 10 6 21 34 13 21 (by omega) (by decide) (by decide) (by decide) (by decide)]
    rw [show 3 * t + (16 + 0) - 7 = 3 * t + 9 by omega, haux t 9 6 21 34 13 21 (by omega) (by decide) (by decide) (by decide) (by decide)]
    rw [show 3 * t + (16 + 0) - 9 = 3 * t + 7 by omega, haux t 7 4 8 13 5 8 (by omega) (by decide) (by decide) (by decide) (by decide)]
    rw [show 3 * t + (16 + 0) - 10 = 3 * t + 6 by omega, haux t 6 4 8 13 5 8 (by omega) (by decide) (by decide) (by decide) (by decide)]
    rw [show 3 * t + (16 + 0) - 12 = 3 * t + 4 by omega, haux t 4 2 3 5 2 3 (by omega) (by decide) (by decide) (by decide) (by decide)]
    rw [show 3 * t + (16 + 0) - 13 = 3 * t + 3 by omega, haux t 3 2 3 5 2 3 (by omega) (by decide) (by decide) (by decide) (by decide)]
    rw [show 3 * t + (16 + 0) - 15 = 3 * t + 1 by omega, haux t 1 0 1 2 1 1 (by omega) (by decide) (by decide) (by decide) (by decide)]
    rw [show 3 * t + (16 + 0) - 16 = 3 * t + 0 by omega, haux t 0 0 1 2 1 1 (by omega) (by decide) (by decide) (by decide) (by decide)]
    rw [show 3 * t + (16 + 0) = 3 * t + 16 by omega, haux t 16 10 144 233 89 144 (by omega) (by decide) (by decide) (by decide) (by decide)]
    push_cast; ring
  · 
    rw [show 3 * t + (16 + 1) - 1 = 3 * t + 16 by omega, haux t 16 10 144 233 89 144 (by omega) (by decide) (by decide) (by decide) (by decide)]
    rw [show 3 * t + (16 + 1) - 3 = 3 * t + 14 by omega, haux t 14 9 89 144 55 89 (by omega) (by decide) (by decide) (by decide) (by decide)]
    rw [show 3 * t + (16 + 1) - 4 = 3 * t + 13 by omega, haux t 13 8 55 89 34 55 (by omega) (by decide) (by decide) (by decide) (by decide)]
    rw [show 3 * t + (16 + 1) - 6 = 3 * t + 11 by omega, haux t 11 7 34 55 21 34 (by omega) (by decide) (by decide) (by decide) (by decide)]
    rw [show 3 * t + (16 + 1) - 7 = 3 * t + 10 by omega, haux t 10 6 21 34 13 21 (by omega) (by decide) (by decide) (by decide) (by decide)]
    rw [show 3 * t + (16 + 1) - 9 = 3 * t + 8 by omega, haux t 8 5 13 21 8 13 (by omega) (by decide) (by decide) (by decide) (by decide)]
    rw [show 3 * t + (16 + 1) - 10 = 3 * t + 7 by omega, haux t 7 4 8 13 5 8 (by omega) (by decide) (by decide) (by decide) (by decide)]
    rw [show 3 * t + (16 + 1) - 12 = 3 * t + 5 by omega, haux t 5 3 5 8 3 5 (by omega) (by decide) (by decide) (by decide) (by decide)]
    rw [show 3 * t + (16 + 1) - 13 = 3 * t + 4 by omega, haux t 4 2 3 5 2 3 (by omega) (by decide) (by decide) (by decide) (by decide)]
    rw [show 3 * t + (16 + 1) - 15 = 3 * t + 2 by omega, haux t 2 1 2 3 1 2 (by omega) (by decide) (by decide) (by decide) (by decide)]
    rw [show 3 * t + (16 + 1) - 16 = 3 * t + 1 by omega, haux t 1 0 1 2 1 1 (by omega) (by decide) (by decide) (by decide) (by decide)]
    rw [show 3 * t + (16 + 1) = 3 * t + 17 by omega, haux t 17 11 233 377 144 233 (by omega) (by decide) (by decide) (by decide) (by decide)]
    push_cast; ring
  · 
    rw [show 3 * t + (16 + 2) - 1 = 3 * t + 17 by omega, haux t 17 11 233 377 144 233 (by omega) (by decide) (by decide) (by decide) (by decide)]
    rw [show 3 * t + (16 + 2) - 3 = 3 * t + 15 by omega, haux t 15 10 144 233 89 144 (by omega) (by decide) (by decide) (by decide) (by decide)]
    rw [show 3 * t + (16 + 2) - 4 = 3 * t + 14 by omega, haux t 14 9 89 144 55 89 (by omega) (by decide) (by decide) (by decide) (by decide)]
    rw [show 3 * t + (16 + 2) - 6 = 3 * t + 12 by omega, haux t 12 8 55 89 34 55 (by omega) (by decide) (by decide) (by decide) (by decide)]
    rw [show 3 * t + (16 + 2) - 7 = 3 * t + 11 by omega, haux t 11 7 34 55 21 34 (by omega) (by decide) (by decide) (by decide) (by decide)]
    rw [show 3 * t + (16 + 2) - 9 = 3 * t + 9 by omega, haux t 9 6 21 34 13 21 (by omega) (by decide) (by decide) (by decide) (by decide)]
    rw [show 3 * t + (16 + 2) - 10 = 3 * t + 8 by omega, haux t 8 5 13 21 8 13 (by omega) (by decide) (by decide) (by decide) (by decide)]
    rw [show 3 * t + (16 + 2) - 12 = 3 * t + 6 by omega, haux t 6 4 8 13 5 8 (by omega) (by decide) (by decide) (by decide) (by decide)]
    rw [show 3 * t + (16 + 2) - 13 = 3 * t + 5 by omega, haux t 5 3 5 8 3 5 (by omega) (by decide) (by decide) (by decide) (by decide)]
    rw [show 3 * t + (16 + 2) - 15 = 3 * t + 3 by omega, haux t 3 2 3 5 2 3 (by omega) (by decide) (by decide) (by decide) (by decide)]
    rw [show 3 * t + (16 + 2) - 16 = 3 * t + 2 by omega, haux t 2 1 2 3 1 2 (by omega) (by decide) (by decide) (by decide) (by decide)]
    rw [show 3 * t + (16 + 2) = 3 * t + 18 by omega, haux t 18 12 377 610 233 377 (by omega) (by decide) (by decide) (by decide) (by decide)]
    push_cast; ring
