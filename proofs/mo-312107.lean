import OMAStatements.S_mo_312107
import Mathlib

namespace OMA.P_mo_312107

open OMA.S_mo_312107

theorem ld_apply {n : ℕ} (color : Fin 3) (i j : Fin n) (x : Placement n) :
    lineDifference color i j x = lineValue color (x i) - lineValue color (x j) := by
  simp [lineDifference]

end OMA.P_mo_312107

theorem OMA.solution : type_of% @OMA.S_mo_312107.main := by
  intro n _ parts _
  constructor
  · rintro ⟨p, hp⟩ color i j hnr hmem
    have hz : ∀ g ∈ OMA.S_mo_312107.withinBlockSpan parts, g p = 0 := by
      intro g hg
      induction hg using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨c, i', j', hr, rfl⟩ := hx
        rw [OMA.P_mo_312107.ld_apply, (hp c i' j').1 hr, sub_self]
      | zero => rfl
      | add x y _ _ hx hy => rw [LinearMap.add_apply, hx, hy, add_zero]
      | smul a x _ hx => rw [LinearMap.smul_apply, hx, smul_zero]
    have h0 := hz _ hmem
    rw [OMA.P_mo_312107.ld_apply, sub_eq_zero] at h0
    exact hnr ((hp color i j).2 h0)
  · intro h
    let ι := {t : Fin 3 × Fin n × Fin n // ¬ (parts t.1).r t.2.1 t.2.2}
    have key : ∀ t : ι, ∃ x ∈ (OMA.S_mo_312107.withinBlockSpan parts).dualCoannihilator,
        OMA.S_mo_312107.lineDifference t.1.1 t.1.2.1 t.1.2.2 x ≠ 0 := by
      intro t
      by_contra hc
      push_neg at hc
      apply h t.1.1 t.1.2.1 t.1.2.2 t.2
      rw [← Subspace.dualCoannihilator_dualAnnihilator_eq
        (W := OMA.S_mo_312107.withinBlockSpan parts)]
      rw [Submodule.mem_dualAnnihilator]
      exact hc
    obtain ⟨x, hxS, hx⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
      (OMA.S_mo_312107.withinBlockSpan parts).dualCoannihilator
      (fun t : ι => OMA.S_mo_312107.lineDifference t.1.1 t.1.2.1 t.1.2.2) key
    refine ⟨x, fun color i j => ⟨fun hr => ?_, fun he => ?_⟩⟩
    · have hmem : OMA.S_mo_312107.lineDifference color i j ∈
          OMA.S_mo_312107.withinBlockSpan parts :=
        Submodule.subset_span ⟨color, i, j, hr, rfl⟩
      have h0 := (Submodule.mem_dualCoannihilator x).1 hxS _ hmem
      rw [OMA.P_mo_312107.ld_apply, sub_eq_zero] at h0
      exact h0
    · by_contra hnr
      apply hx ⟨(color, i, j), hnr⟩
      show OMA.S_mo_312107.lineDifference color i j x = 0
      rw [OMA.P_mo_312107.ld_apply, he, sub_self]
