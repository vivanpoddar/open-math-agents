import OMAStatements.S_mo_44771
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_44771.main := by
  intro C _ _ M N A f g _ _
  have hw : CommSq (pullback.fst f g) (pullback.snd f g)
      (biprod.inl ≫ factorThruImage (biprod.desc f g))
      (biprod.inr ≫ factorThruImage (biprod.desc f g)) := ⟨by
    rw [← cancel_mono (image.ι (biprod.desc f g))]
    simp [pullback.condition]⟩
  have hS1 : (ShortComplex.mk (biprod.lift (pullback.fst f g) (pullback.snd f g))
      (biprod.desc f (-g)) (by simp [pullback.condition])).Exact :=
    (IsPullback.of_hasPullback f g).exact_shortComplex'
  let S2 : ShortComplex C := ShortComplex.mk
      (biprod.lift (pullback.fst f g) (-pullback.snd f g))
      (biprod.desc (biprod.inl ≫ factorThruImage (biprod.desc f g))
        (biprod.inr ≫ factorThruImage (biprod.desc f g))) (by simp [hw.w])
  let φ : S2 ⟶ ShortComplex.mk (biprod.lift (pullback.fst f g) (pullback.snd f g))
      (biprod.desc f (-g)) (by simp [pullback.condition]) :=
    { τ₁ := 𝟙 _
      τ₂ := biprod.map (𝟙 M) (-𝟙 N)
      τ₃ := image.ι _
      comm₁₂ := by apply biprod.hom_ext <;> simp [S2]
      comm₂₃ := by apply biprod.hom_ext' <;> simp [S2] }
  have : IsIso φ.τ₂ := ⟨⟨biprod.map (𝟙 M) (-𝟙 N), by apply biprod.hom_ext' <;> simp [φ, S2],
    by apply biprod.hom_ext' <;> simp [φ, S2]⟩⟩
  have : Mono φ.τ₃ := (inferInstance : Mono (image.ι (biprod.desc f g)))
  have : Epi φ.τ₁ := (inferInstance : Epi (𝟙 (pullback f g)))
  have hS2 : S2.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 hS1
  have hg : S2.g = factorThruImage (biprod.desc f g) := by
    apply biprod.hom_ext' <;> simp [S2]
  have : Epi (factorThruImage (biprod.desc f g)) := ⟨fun _ _ w => image.ext _ w⟩
  have : Epi S2.g := by rw [hg]; infer_instance
  exact IsPushout.of_isColimit ((hw.isColimitEquivIsColimitCokernelCofork).symm hS2.gIsCokernel)
