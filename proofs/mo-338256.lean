import OMAStatements.S_mo_338256
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_338256.main := by
  intro m n hn
  constructor
  · intro h
    haveI : NeZero n := ⟨hn.ne'⟩
    have hc : Fintype.card (Multiplicative (ZMod n)) = n := by simp [ZMod.card]
    have := h (Multiplicative (ZMod n)) hc (Multiplicative.ofAdd 1)
    rw [← ofAdd_nsmul, ofAdd_eq_one, nsmul_one] at this
    exact (ZMod.natCast_eq_zero_iff m n).1 this
  · rintro ⟨k, rfl⟩ G _ _ hcard g
    rw [pow_mul, ← hcard, pow_card_eq_one, one_pow]
