import OMAStatements.S_arxiv_2011_09593
import Mathlib

namespace OMAFib5
open OMA.S_arxiv_2011_09593

lemma pascal (n : ℕ) (i : ZMod 5) : row (n + 1) i = row n i + row n (i - 1) := by
  unfold row
  rw [Finset.sum_range_succ']
  have hsplit : ∀ j ∈ Finset.range (n + 1),
      (if (((j + 1 : ℕ) : ZMod 5) = i) then ((n + 1).choose (j + 1) : ℤ) else 0) =
        (if ((j : ZMod 5) = i - 1) then (n.choose j : ℤ) else 0) +
        (if (((j + 1 : ℕ) : ZMod 5) = i) then (n.choose (j + 1) : ℤ) else 0) := by
    intro j _
    have e : (((j + 1 : ℕ) : ZMod 5) = i) ↔ ((j : ZMod 5) = i - 1) := by
      push_cast; constructor <;> intro h <;> [rw [← h]; rw [h]] <;> ring
    by_cases h : ((j : ZMod 5) = i - 1)
    · rw [if_pos (e.2 h), if_pos h, if_pos (e.2 h), Nat.choose_succ_succ]; push_cast; ring
    · rw [if_neg (fun h' => h (e.1 h')), if_neg h, if_neg (fun h' => h (e.1 h'))]; simp
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have h2 : (∑ j ∈ Finset.range (n + 1 + 1),
      (if ((j : ZMod 5) = i) then (n.choose j : ℤ) else 0)) =
      (∑ j ∈ Finset.range (n + 1),
        (if (((j + 1 : ℕ) : ZMod 5) = i) then (n.choose (j + 1) : ℤ) else 0)) +
      (if (((0 : ℕ) : ZMod 5) = i) then (n.choose 0 : ℤ) else 0) := by
    rw [Finset.sum_range_succ']
  have h3 : (∑ j ∈ Finset.range (n + 1 + 1),
      (if ((j : ZMod 5) = i) then (n.choose j : ℤ) else 0)) =
      (∑ j ∈ Finset.range (n + 1),
      (if ((j : ZMod 5) = i) then (n.choose j : ℤ) else 0)) := by
    rw [Finset.sum_range_succ, Nat.choose_succ_self]; simp
  simp only [Nat.choose_zero_right, Nat.choose_succ_self_right] at h2 ⊢
  linarith

lemma rec (n : ℕ) (i : ZMod 5) :
    centered (n + 1) i = centered n (i + 3) + centered n (i + 2) := by
  unfold centered
  rw [pascal]
  congr 2 <;> push_cast <;> ring_nf <;> decide

end OMAFib5

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_09593.main := by
  intro n
  simp only
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
  | succ n ih =>
    obtain ⟨h14, h23, hx, hy⟩ := ih
    have r0 := OMAFib5.rec (n + 1) 0
    have r1 := OMAFib5.rec (n + 1) 1
    have r2 := OMAFib5.rec (n + 1) 2
    have r3 := OMAFib5.rec (n + 1) 3
    have r4 := OMAFib5.rec (n + 1) 4
    norm_num at r0 r1 r2 r3 r4
    have e5 : (5 : ZMod 5) = 0 := by decide
    have e6 : (6 : ZMod 5) = 1 := by decide
    have e7 : (7 : ZMod 5) = 2 := by decide
    rw [e5] at r2 r3; rw [e6] at r3 r4; rw [e7] at r4
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [r1, r4]; linarith
    · rw [r2, r3]; linarith
    · rw [r0, r1, pow_succ]
      linarith [hx, hy, h14, h23]
    · rw [r1, r2]
      rw [show n + 1 + 1 = n + 2 by rfl, Nat.fib_add_two]; push_cast
      rw [pow_succ]
      linarith [hx, hy, h14, h23]
