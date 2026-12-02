import OMAStatements.S_mse_2861089
import Mathlib

namespace OMA.P_mse_2861089
open OMA.S_mse_2861089

theorem mono_insert {V : Type} [DecidableEq V] (colour : V → V → Bool)
    (hsym : ∀ x y, colour x y = colour y x) (c : Bool) (x : V) (t : Finset V)
    (ht : monochromatic colour c t) (hx : ∀ y ∈ t, colour x y = c) :
    monochromatic colour c (insert x t) := by
  intro p hp q hq hpq
  rw [Finset.mem_insert] at hp hq
  rcases hp with rfl | hp <;> rcases hq with rfl | hq
  · exact absurd rfl hpq
  · exact hx q hq
  · rw [hsym]; exact hx p hp
  · exact ht p hp q hq hpq

theorem ramsey {V : Type} [DecidableEq V] (colour : V → V → Bool)
    (hsym : ∀ x y, colour x y = colour y x) :
    ∀ a b : ℕ, ∀ s : Finset V, (a + b).choose a ≤ s.card →
      (∃ t ⊆ s, a + 1 ≤ t.card ∧ monochromatic colour true t) ∨
      (∃ t ⊆ s, b + 1 ≤ t.card ∧ monochromatic colour false t) := by
  intro a
  induction a with
  | zero =>
    intro b s hs
    simp only [zero_add, Nat.choose_zero_right] at hs
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    left
    refine ⟨{x}, by simpa using hx, by simp, ?_⟩
    intro p hp q hq hpq
    simp at hp hq
    exact absurd (hp.trans hq.symm) hpq
  | succ a iha =>
    intro b
    induction b with
    | zero =>
      intro s hs
      simp only [add_zero, Nat.choose_self] at hs
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
      right
      refine ⟨{x}, by simpa using hx, by simp, ?_⟩
      intro p hp q hq hpq
      simp at hp hq
      exact absurd (hp.trans hq.symm) hpq
    | succ b ihb =>
      intro s hs
      have hchoose : (a + 1 + (b + 1)).choose (a + 1) =
          (a + (b + 1)).choose a + (a + 1 + b).choose (a + 1) := by
        rw [show a + 1 + (b + 1) = (a + b + 1) + 1 by ring, Nat.choose_succ_succ,
          show a + (b + 1) = a + b + 1 by ring, show a + 1 + b = a + b + 1 by ring]
      have hpos1 : 0 < (a + (b + 1)).choose a := Nat.choose_pos (by omega)
      have hpos2 : 0 < (a + 1 + b).choose (a + 1) := Nat.choose_pos (by omega)
      rw [hchoose] at hs
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
      set R := (s.erase x).filter (fun y => colour x y = true) with hR
      set B := (s.erase x).filter (fun y => ¬ colour x y = true) with hB
      have hcard : R.card + B.card = s.card - 1 := by
        rw [hR, hB, Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem hx]
      have hRs : R ⊆ s.erase x := Finset.filter_subset _ _
      have hBs : B ⊆ s.erase x := Finset.filter_subset _ _
      have hxR : x ∉ R := fun h => by simpa using hRs h
      have hxB : x ∉ B := fun h => by simpa using hBs h
      by_cases hRc : (a + (b + 1)).choose a ≤ R.card
      · rcases iha (b + 1) R hRc with ⟨t, htR, htc, htm⟩ | ⟨t, htR, htc, htm⟩
        · left
          refine ⟨insert x t, ?_, ?_, ?_⟩
          · intro y hy
            rw [Finset.mem_insert] at hy
            rcases hy with rfl | hy
            · exact hx
            · exact Finset.mem_of_mem_erase (hRs (htR hy))
          · rw [Finset.card_insert_of_notMem (fun h => hxR (htR h))]; omega
          · apply mono_insert colour hsym true x t htm
            intro y hy
            have := htR hy
            rw [hR, Finset.mem_filter] at this
            exact this.2
        · right
          exact ⟨t, fun y hy => Finset.mem_of_mem_erase (hRs (htR hy)), htc, htm⟩
      · have hBc : (a + 1 + b).choose (a + 1) ≤ B.card := by omega
        rcases ihb B hBc with ⟨t, htB, htc, htm⟩ | ⟨t, htB, htc, htm⟩
        · left
          exact ⟨t, fun y hy => Finset.mem_of_mem_erase (hBs (htB hy)), htc, htm⟩
        · right
          refine ⟨insert x t, ?_, ?_, ?_⟩
          · intro y hy
            rw [Finset.mem_insert] at hy
            rcases hy with rfl | hy
            · exact hx
            · exact Finset.mem_of_mem_erase (hBs (htB hy))
          · rw [Finset.card_insert_of_notMem (fun h => hxB (htB h))]; omega
          · apply mono_insert colour hsym false x t htm
            intro y hy
            have := htB hy
            rw [hB, Finset.mem_filter] at this
            simpa using this.2

end OMA.P_mse_2861089

open OMA.S_mse_2861089 OMA.P_mse_2861089 in
theorem OMA.solution : type_of% @OMA.S_mse_2861089.main := by
  intro V _ colour hsym
  refine ⟨ramsey colour hsym, ?_⟩
  intro n s hs
  have hc : (n + n).choose n ≤ 4 ^ n := by
    calc (n + n).choose n ≤ 2 ^ (n + n) := Nat.choose_le_two_pow _ _
      _ = 4 ^ n := by rw [← two_mul, pow_mul]; norm_num
  rcases ramsey colour hsym n n s (hc.trans hs) with ⟨t, hts, htc, htm⟩ | ⟨t, hts, htc, htm⟩
  · exact ⟨true, t, hts, htc, htm⟩
  · exact ⟨false, t, hts, htc, htm⟩
