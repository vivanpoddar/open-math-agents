import OMAStatements.S_oeis_a098216
import Mathlib

open OMA.S_oeis_a098216 in
theorem OMA.solution : type_of% @OMA.S_oeis_a098216.main := by
  intro hg k hk hrep
  have key : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → p * q - (p * q).totient = p + q - 1 := by
    intro p q hp hq hne
    rw [Nat.totient_mul ((Nat.coprime_primes hp hq).2 hne), Nat.totient_prime hp,
      Nat.totient_prime hq]
    obtain ⟨a, rfl⟩ : ∃ a, p = a + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, q = b + 1 := ⟨q - 1, by have := hq.two_le; omega⟩
    simp only [Nat.add_sub_cancel]
    have : (a + 1) * (b + 1) = a * b + (a + b + 1) := by ring
    omega
  refine ⟨⟨fun ⟨p, q, hp, hq, hpq⟩ => ?_, fun hk1 => ?_⟩, fun p q hp hq hpq hne => ?_⟩
  · have := hp.two_le; have := hq.two_le; omega
  · obtain ⟨j, rfl⟩ := hk
    exact hg (2 * j + 1 + 1) (by omega) ⟨j + 1, by ring⟩
  · have hk' : p * q - (p * q).totient = k := by rw [key p q hp hq hne]; omega
    refine ⟨hk', ?_, ?_, ?_⟩
    · exact Nat.mul_pos hp.pos hq.pos
    · exact Nat.not_prime_mul hp.one_lt.ne' hq.one_lt.ne'
    · rw [hk']; exact hrep
