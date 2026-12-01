import OMAStatements.S_mo_139918
import Mathlib

open OMA.S_mo_139918 in
theorem OMA.solution : type_of% @OMA.S_mo_139918.main := by
  intro X _ R S B hrefl hsymm hS hB hcard
  classical
  have hUc : (S.biUnion (forbidden R)).card ≤ S.card * B := by
    calc (S.biUnion (forbidden R)).card ≤ ∑ x ∈ S, (forbidden R x).card := Finset.card_biUnion_le
      _ ≤ ∑ x ∈ S, B := Finset.sum_le_sum hB
      _ = S.card * B := by simp
  obtain ⟨x, hx⟩ : ∃ x, x ∉ S.biUnion (forbidden R) := by
    by_contra h
    push_neg at h
    have hsub : (Finset.univ : Finset X) ⊆ S.biUnion (forbidden R) := fun y _ => h y
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle
    omega
  have nR : ∀ y ∈ S, ¬ R y x := by
    intro y hy hR
    apply hx
    rw [Finset.mem_biUnion]
    exact ⟨y, hy, by simp [forbidden, hR]⟩
  have hxS : x ∉ S := fun hxS => nR x hxS (hrefl x)
  refine ⟨insert x S, Finset.subset_insert _ _, ?_, Finset.card_lt_card (Finset.ssubset_insert hxS)⟩
  intro a ha b hb hab
  rw [Finset.mem_insert] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact absurd rfl hab
  · exact fun h => nR b hb (hsymm _ _ h)
  · exact nR a ha
  · exact hS a ha b hb hab
