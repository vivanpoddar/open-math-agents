import OMAStatements.S_oeis_a084596
import Mathlib

open OMA.S_oeis_a084596

theorem OMA.solution : type_of% @OMA.S_oeis_a084596.main := by
  have h0 : (0 : ℕ) ∈ {m | a014085 m = 0} := by
    show a014085 0 = 0
    decide
  have hiff : ∀ m : ℕ, a014085 m = 0 ↔ ¬ ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ p.Prime := by
    intro m
    unfold a014085
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · rintro h ⟨p, h1, h2, hp⟩
      exact h (Finset.mem_Ioo.2 ⟨h1, h2⟩) hp
    · intro h p hp hpp
      exact h ⟨p, (Finset.mem_Ioo.1 hp).1, (Finset.mem_Ioo.1 hp).2, hpp⟩
  unfold a084596
  constructor
  · intro h
    have hs : {m | a014085 m = 0} = {0} := by
      ext m
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · intro hm
        by_contra hne
        exact (hiff m).1 hm (h m (Nat.pos_of_ne_zero hne))
      · rintro rfl
        exact h0
    rw [hs, Set.encard_singleton]
  · intro h m hm
    obtain ⟨x, hx⟩ := Set.encard_eq_one.1 h
    have hx0 : (0 : ℕ) = x := by
      have := h0
      rw [hx] at this
      exact this
    by_contra hne
    have hmem : m ∈ {m | a014085 m = 0} := (hiff m).2 hne
    rw [hx] at hmem
    have : m = x := hmem
    omega
