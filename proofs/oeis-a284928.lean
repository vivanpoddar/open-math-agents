import OMAStatements.S_oeis_a284928
import Mathlib

open OMA.S_oeis_a284928

theorem OMA.solution : type_of% @OMA.S_oeis_a284928.main := by
  have hno : ∀ k : ℕ, k = 0 ∨ k = 1 → ¬ ∃ p q, PairAt k p q := by
    rintro k hk ⟨p, q, hp, hq, e⟩
    have h1 := hp.two_le
    have h2 := hq.two_le
    rcases hk with rfl | rfl <;> omega
  refine ⟨fun k hk => ⟨hno k hk, fun p q h => absurd ⟨p, q, h⟩ (hno k hk)⟩, ?_⟩
  intro hG k hk
  obtain ⟨p, q, hp, hq, e⟩ := hG (2 * k) hk (even_two_mul k)
  exact ⟨p, q, hp, hq, e⟩
