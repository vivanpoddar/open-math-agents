import OMAStatements.S_mo_19750
import Mathlib

open MeasureTheory

namespace OMA.P_mo_19750

open OMA.S_mo_19750

theorem part1 (Ω S T : Type) [MeasurableSpace Ω] [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (μ : Measure Ω) (Y : ℕ → Ω → S) (π : S → T)
    (hY : ∀ n, Measurable (Y n)) (s n : ℕ) (w : Fin n → T) :
    blockProb μ (fun n x => π (Y n x)) s w = liftedProb μ Y π s w := by
  unfold blockProb liftedProb
  have hU : blockEvent (fun n x => π (Y n x)) s w =
      ⋃ v : {v : Fin n → S // ∀ i, π (v i) = w i}, blockEvent Y s v.val := by
    ext x
    simp only [blockEvent, Set.mem_iUnion, Set.mem_setOf_eq]
    constructor
    · intro h
      exact ⟨⟨fun i => Y (s + i.val) x, h⟩, fun i => rfl⟩
    · rintro ⟨⟨v, hv⟩, hx⟩ i
      simp only at hx
      rw [hx i]; exact hv i
  rw [hU]
  apply measure_iUnion
  · intro v v' hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    apply hne
    apply Subtype.ext
    funext i
    simp only [blockEvent, Set.mem_setOf_eq] at hx hx'
    rw [← hx i, ← hx' i]
  · intro v
    have : blockEvent Y s v.val = ⋂ i : Fin n, (Y (s + i.val)) ⁻¹' {v.val i} := by
      ext x; simp [blockEvent]
    rw [this]
    exact MeasurableSet.iInter (fun i => hY _ (measurableSet_singleton _))

end OMA.P_mo_19750

open OMA.S_mo_19750 in
theorem OMA.solution : type_of% @OMA.S_mo_19750.main := by
  intro Ω S T _ _ _ _ μ _ Y π hY
  have h1 := OMA.P_mo_19750.part1 Ω S T μ Y π hY
  refine ⟨h1, ?_⟩
  unfold isMarkov
  simp only [h1]
