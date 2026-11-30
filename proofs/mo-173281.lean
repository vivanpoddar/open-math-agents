import OMAStatements.S_mo_173281
import Mathlib

open OMA.S_mo_173281

namespace OMA.P_mo_173281

theorem p1 {G : Type*} [Group G] (u v : G) :
    solves (MulAut.conj u) (MulAut.conj u) u v (u * v) := by
  simp only [solves, MulAut.conj_apply]
  group

end OMA.P_mo_173281

theorem OMA.solution : type_of% @OMA.S_mo_173281.main := by
  refine ⟨fun G _ u v => OMA.P_mo_173281.p1 u v, ?_⟩
  refine ⟨MulAut.conj (FreeGroup.of true), MulAut.conj (FreeGroup.of true), FreeGroup.of true,
    FreeGroup.of false, FreeGroup.of true * FreeGroup.of false, Commute.refl _,
    OMA.P_mo_173281.p1 _ _, ?_⟩
  intro h
  let φ : FreeGroup Bool →* Equiv.Perm (Fin 3) :=
    FreeGroup.lift (fun b => if b then Equiv.swap 0 1 else Equiv.swap 1 2)
  have := congrArg φ h.eq
  simp only [map_mul, φ, FreeGroup.lift_apply_of] at this
  revert this
  decide
