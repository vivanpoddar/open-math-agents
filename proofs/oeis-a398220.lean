import OMAStatements.S_oeis_a398220
import Mathlib

open OMA.S_oeis_a398220 in
theorem OMA.solution : type_of% @OMA.S_oeis_a398220.main := by
  intro n H hcard hH p hp
  by_cases hle : p ≤ 2 ^ n
  · refine ⟨0, hp.pos, ?_⟩
    intro x hx h0
    obtain ⟨hxp, hxn⟩ := hH x hx
    have hd : p ∣ x := Nat.dvd_of_mod_eq_zero h0
    rcases hxp.eq_one_or_self_of_dvd p hd with h | h
    · exact hp.one_lt.ne' h
    · omega
  · push_neg at hle
    have hlt : (H.image (· % p)).card < (Finset.range p).card := by
      rw [Finset.card_range]
      exact lt_of_le_of_lt (Finset.card_image_le.trans hcard.le) hle
    obtain ⟨r, hr, hrn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨r, Finset.mem_range.mp hr, ?_⟩
    intro x hx hxr
    exact hrn (Finset.mem_image.mpr ⟨x, hx, hxr⟩)
