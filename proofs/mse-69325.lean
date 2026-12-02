import OMAStatements.S_mse_69325
import Mathlib

open OMA.S_mse_69325 in
theorem OMA.solution : type_of% @OMA.S_mse_69325.main := by
  refine ⟨⟨fun d p => match d with
    | none => p.1
    | some k => p.2 - k * p.1, ?_⟩, ?_⟩
  · unfold valid
    decide +kernel
  · intro D _ g hg
    classical
    obtain ⟨h1, h2⟩ := hg
    let p0 : Golfer := 0
    let S : D → Finset Golfer := fun d =>
      (Finset.univ.filter fun q => g d q = g d p0).erase p0
    have hS : ∀ d, (S d).card = 4 := by
      intro d
      simp only [S]
      rw [Finset.card_erase_of_mem (by simp), h1 d (g d p0)]
    have hdisj : ∀ d ∈ (Finset.univ : Finset D), ∀ e ∈ (Finset.univ : Finset D), d ≠ e →
        Disjoint (S d) (S e) := by
      intro d _ e _ hne
      rw [Finset.disjoint_left]
      intro q hqd hqe
      simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hqd hqe
      exact hqd.1 (h2 d e hne q p0 hqd.2 hqe.2)
    have hsub : Finset.univ.biUnion S ⊆ Finset.univ.erase p0 := by
      intro q hq
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S, Finset.mem_erase] at hq
      obtain ⟨d, hd, _⟩ := hq
      simp [hd]
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj] at hcard
    simp only [hS, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hcard
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hcard
    have h25 : Fintype.card Golfer = 25 := rfl
    rw [h25] at hcard
    omega
