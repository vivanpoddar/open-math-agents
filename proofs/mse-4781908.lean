import OMAStatements.S_mse_4781908
import Mathlib

open OMA.S_mse_4781908 in
theorem OMA.solution : type_of% @OMA.S_mse_4781908.main := by
  intro V _ G k
  constructor
  · rintro ⟨S, hS, hk⟩
    have dom : ∀ c : Bool, dominates (doubled G) (S.image (fun v => (v, c))) := by
      intro c p
      obtain ⟨v, b⟩ := p
      obtain ⟨u, hu, h⟩ := hS v
      refine ⟨(u, c), Finset.mem_image_of_mem _ hu, ?_⟩
      rcases h with rfl | h
      · by_cases hb : c = b
        · left; rw [hb]
        · right; exact Or.inr ⟨rfl, hb⟩
      · right; exact Or.inl h
    refine ⟨S.image (fun v => (v, false)), S.image (fun v => (v, true)), dom false, dom true, ?_⟩
    have hdisj : S.image (fun v => (v, false)) ∩ S.image (fun v => (v, true)) = ∅ := by
      ext p
      simp only [Finset.mem_inter, Finset.mem_image, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨a, _, rfl⟩ ⟨b, _, h⟩
      simp at h
    rw [hdisj, Finset.card_empty]
    have h1 := Finset.card_image_le (s := S) (f := fun v => (v, false))
    have h2 := Finset.card_image_le (s := S) (f := fun v => (v, true))
    omega
  · rintro ⟨A, B, hA, hB, hcard⟩
    have proj : ∀ C : Finset (V × Bool), dominates (doubled G) C →
        dominates G (C.image Prod.fst) := by
      intro C hC v
      obtain ⟨⟨u, b⟩, hu, h⟩ := hC (v, false)
      refine ⟨u, Finset.mem_image_of_mem _ hu, ?_⟩
      rcases h with h | h
      · left; exact congrArg Prod.fst h
      · rcases h with h | ⟨h1, _⟩
        · right; exact h
        · left; exact h1
    rcases le_total A.card B.card with h | h
    · exact ⟨A.image Prod.fst, proj A hA, Finset.card_image_le.trans (by omega)⟩
    · exact ⟨B.image Prod.fst, proj B hB, Finset.card_image_le.trans (by omega)⟩
