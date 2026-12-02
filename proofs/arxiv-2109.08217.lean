import OMAStatements.S_arxiv_2109_08217
import Mathlib

open OMA.S_arxiv_2109_08217

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_08217.main := by
  intro F _ x hx h
  have key1 : ∀ n : ℤ, K (x n) (x (n + 1)) = (x n + x (n + 2)) / x (n + 1) := by
    intro n
    have ha := hx n
    have hb := hx (n + 1)
    have e := h n
    unfold K
    rw [eq_div_iff hb]
    field_simp
    linear_combination -e
  have key2 : ∀ n : ℤ, K (x (n + 1)) (x (n + 2)) = (x n + x (n + 2)) / x (n + 1) := by
    intro n
    have hb := hx (n + 1)
    have hc := hx (n + 2)
    have e := h n
    unfold K
    rw [eq_div_iff hb]
    field_simp
    linear_combination -e
  have stepf : ∀ n : ℤ, K (x (n + 1)) (x (n + 1 + 1)) = K (x n) (x (n + 1)) := by
    intro n
    rw [show n + 1 + 1 = n + 2 by ring, key1, key2]
  have const : ∀ n : ℤ, K (x n) (x (n + 1)) = K (x 0) (x (0 + 1)) := by
    intro n
    induction n using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [stepf, ih]
    | pred i ih =>
      have := stepf (-(i : ℤ) - 1)
      rw [show -(i : ℤ) - 1 + 1 = -(i : ℤ) by ring] at this
      rw [show -(i : ℤ) - 1 + 1 = -(i : ℤ) by ring, ← this]
      exact ih
  have c1 : K (x 1) (x 2) = K (x 0) (x (0 + 1)) := by
    have := const 1
    rwa [show (1 : ℤ) + 1 = 2 by norm_num] at this
  refine ⟨fun n => by rw [const n, c1], fun n => ?_⟩
  have e1 : K (x 1) (x 2) = (x n + x (n + 2)) / x (n + 1) := by
    rw [c1, ← const n, key1]
  rw [e1]
  have hb := hx (n + 1)
  field_simp
  ring
