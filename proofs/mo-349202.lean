import OMAStatements.S_mo_349202
import Mathlib

open CategoryTheory CategoryTheory.Limits Opposite

theorem OMA.solution : type_of% @OMA.S_mo_349202.main := by
  intro C _
  have hΩ : ∀ J : GrothendieckTopology C,
      Presheaf.IsSheaf J (Functor.closedSieves J).toFunctor :=
    fun J => (isSheaf_iff_isSheaf_of_type J _).2 (classifier_isSheaf J)
  refine ⟨fun J => ⟨fun h => ?_, fun h F => ⟨Sheaf.isTerminalOfEqTop h F⟩⟩, fun J K hJK => ?_, fun J => ?_⟩
  · -- every sheaf terminal ⇒ J = ⊤
    let Ω : Sheaf J (Type _) := ⟨(Functor.closedSieves J).toFunctor, hΩ J⟩
    obtain ⟨hT⟩ := h Ω
    let G : Sheaf J (Type _) := Sheaf.terminal J Types.isTerminalPUnit
    let s₁ : G ⟶ Ω := ⟨{
      app := fun Y => TypeCat.ofHom (fun _ => ⟨(⊤ : Sieve Y.unop), (J.isClosed_iff_close_eq_self ⊤).2 ((J.close_eq_top_iff_mem ⊤).2 (J.top_mem _))⟩)
      naturality := by
        intro Y Z f; ext x
        apply Subtype.ext
        exact (Sieve.pullback_top (f := f.unop)).symm }⟩
    let s₂ : G ⟶ Ω := ⟨{
      app := fun Y => TypeCat.ofHom (fun _ => ⟨J.close ⊥, J.close_isClosed _⟩)
      naturality := by
        intro Y Z f; ext x
        apply Subtype.ext
        have e : Sieve.pullback f.unop (J.close (⊥ : Sieve Y.unop)) = J.close (⊥ : Sieve Z.unop) := by
          rw [← J.pullback_close, Sieve.pullback_bot]
        exact e.symm }⟩
    have hs : s₁ = s₂ := hT.hom_ext _ _
    have hbot : ∀ X : C, (⊥ : Sieve X) ∈ J X := by
      intro X
      have := congrArg (fun s : G ⟶ Ω => (s.hom.app (op X) PUnit.unit).1) hs
      have h2 : (⊤ : Sieve X) = J.close ⊥ := this
      exact (J.close_eq_top_iff_mem ⊥).1 h2.symm
    refine eq_top_iff.2 ?_
    intro X S _
    exact J.superset_covering bot_le (hbot X)
  · refine ⟨fun P hP => ?_, ⟨(Functor.closedSieves J).toFunctor, hΩ J, fun hK => ?_⟩⟩
    · rw [isSheaf_iff_isSheaf_of_type] at hP ⊢
      exact Presieve.isSheaf_of_le P hJK.le hP
    · rw [isSheaf_iff_isSheaf_of_type] at hK
      have := le_topology_of_closedSieves_isSheaf hK
      exact absurd this (not_le_of_gt hJK)
  · constructor
    · intro h
      have := le_topology_of_closedSieves_isSheaf
        ((isSheaf_iff_isSheaf_of_type J _).1 (h (Functor.closedSieves ⊥).toFunctor))
      exact le_bot_iff.1 this
    · rintro rfl P
      exact (isSheaf_iff_isSheaf_of_type _ _).2 (Presieve.isSheaf_bot)
