import OMAStatements.S_mo_25588
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_25588.main := by
  let X : Cat.{0, 0} := Cat.of (Discrete PUnit.{1})
  have hss : ∀ a b : (X : Type), Subsingleton (a ⟶ b) := fun a b =>
    ⟨fun f g => by
      rcases f with ⟨⟨f⟩⟩; rcases g with ⟨⟨g⟩⟩; rfl⟩
  have hsub : ∀ (F G : X ⥤ X) (a b : F ⟶ G), a = b := by
    intro F G a b
    ext x
    exact Subsingleton.elim _ _
  refine ⟨X, X, 𝟭 X, 𝟭 X, ⟨Adjunction.id⟩, Monad.id X, 𝟙 _, fun T' q => ?_⟩
  refine ⟨⟨q, ?_, ?_⟩, ?_, ?_⟩
  · intro x; exact Subsingleton.elim _ _
  · intro x; exact Subsingleton.elim _ _
  · exact hsub _ _ _ _
  · intro t _
    apply MonadHom.ext
    funext x
    exact Subsingleton.elim _ _
