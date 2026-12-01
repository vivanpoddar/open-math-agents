import OMAStatements.S_mo_267905
import Mathlib

open Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_267905.main := by
  intro A a b c d ha hb hc hd
  have key : ∀ p q r s : ℤ, p ∈ A → q ∈ A → r ∈ A → s ∈ A →
      (p + q) - (r + s) ∈ (A + A) - (A + A) :=
    fun p q r s hp hq hr hs => Finset.sub_mem_sub (Finset.add_mem_add hp hq) (Finset.add_mem_add hr hs)
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · convert key a a a a ha ha ha ha using 1
    ring
  · convert key a c b c ha hc hb hc using 1
    ring
  · convert key a c a d ha hc ha hd using 1
    ring
  · convert key a c b d ha hc hb hd using 1
    ring
