import OMAStatements.S_arxiv_2512_24221
import Mathlib

namespace OMA.P_arxiv_2512_24221
open OMA.S_arxiv_2512_24221

theorem nc (g : ℕ) : ∀ k : ℕ, nimCopies k g = if k % 2 = 0 then 0 else g := by
  intro k
  induction k with
  | zero => simp [nimCopies]
  | succ k ih =>
    rw [nimCopies, ih]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [if_pos h, if_neg (by omega)]; simp
    · rw [if_neg (by omega), if_pos (by omega)]; simp

theorem star (n : ℕ) (hn : 0 < n) : starValue n = if n % 2 = 0 then 2 else 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [starValue, nc]
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [if_pos h, if_neg (by omega)]; decide
  · rw [if_neg (by omega), if_pos (by omega)]; decide

end OMA.P_arxiv_2512_24221

open OMA.S_arxiv_2512_24221 OMA.P_arxiv_2512_24221 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2512_24221.main := by
  refine ⟨star, ?_⟩
  intro n m hn hm
  rcases Nat.mod_two_eq_zero_or_one m with hme | hmo
  · rw [if_pos hme]
    have hs : starValue m = 2 := by rw [star m hm, if_pos hme]
    have key : ∀ n, treeValue m n = 1 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [treeValue, ih, hs, nc, nc, nc]
        have h1 : ((n + 1) * m) % 2 = 0 := by simp [Nat.mul_mod, hme]
        have h2 : (m - 1) % 2 = 1 := by omega
        rw [if_pos h1, if_neg (by omega : ¬ (m - 1) % 2 = 0)]
        rcases Nat.mod_two_eq_zero_or_one n with h | h
        · rw [if_pos h]; decide
        · rw [if_neg (by omega)]; decide
    exact key n
  · rw [if_neg (by omega)]
    have hs : starValue m = 1 := by rw [star m hm, if_neg (by omega)]
    have key : ∀ n, 0 < n → treeValue m n = if n % 2 = 0 then 3 else 2 := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        rw [treeValue, hs, nc, nc, nc]
        have h2 : (m - 1) % 2 = 0 := by omega
        rw [if_pos h2]
        have hpar : ((n + 1) * m) % 2 = (n + 1) % 2 := by
          rw [Nat.mul_mod, hmo, mul_one, Nat.mod_mod]
        rw [hpar]
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · subst h0; simp [treeValue, mex]
        · rw [ih h0]
          rcases Nat.mod_two_eq_zero_or_one n with h | h
          · have hn1 : (n + 1) % 2 = 1 := by omega
            simp [h, hn1, mex]
          · have hn1 : (n + 1) % 2 = 0 := by omega
            simp [h, hn1, mex]
    exact key n hn
