import OMAStatements.S_mo_427464
import Mathlib

namespace OMA.P_mo_427464

open OMA.S_mo_427464

theorem hol_conj {V E G : Type} [Group G] {s t : E → V} (A B : E → G) (g : V → G)
    (hg : ∀ e, B e = (g (s e))⁻¹ * A e * g (t e)) :
    ∀ {x y : V} (p : Walk s t x y), hol B p = (g x)⁻¹ * hol A p * g y := by
  intro x y p
  induction p with
  | nil v => simp [hol]
  | edge e => simp only [hol, hg e]
  | append p q ihp ihq => simp only [hol, ihp, ihq]; group
  | reverse p ih => simp only [hol, ih]; group

theorem hol_cast {V E G : Type} [Group G] {s t : E → V} (F : E → G) :
    ∀ (a b y : V) (hab : a = b) (p : Walk s t a y), hol F (hab ▸ p : Walk s t b y) = hol F p := by
  intro a b y hab p
  subst hab
  rfl

end OMA.P_mo_427464

open OMA.S_mo_427464 OMA.P_mo_427464 in
theorem OMA.solution : type_of% @OMA.S_mo_427464.main := by
  intro V E G _ _ _ _ s t A B
  constructor
  · rintro ⟨g, hg⟩ v
    exact ⟨g v, fun p => hol_conj A B g hg p⟩
  · intro h
    choose c hc using h
    let S : Setoid V := ⟨fun x y => Nonempty (Walk s t x y),
      ⟨fun x => ⟨Walk.nil x⟩, fun ⟨p⟩ => ⟨Walk.reverse p⟩, fun ⟨p⟩ ⟨q⟩ => ⟨Walk.append p q⟩⟩⟩
    let r : V → V := fun w => (Quotient.mk S w).out
    have hrw : ∀ w, Nonempty (Walk s t (r w) w) := fun w => Quotient.mk_out (s := S) w
    let π : ∀ w, Walk s t (r w) w := fun w => Classical.choice (hrw w)
    refine ⟨fun w => (hol A (π w))⁻¹ * c (r w) * hol B (π w), fun e => ?_⟩
    have hre : r (s e) = r (t e) := by
      show (Quotient.mk S (s e)).out = (Quotient.mk S (t e)).out
      rw [Quotient.sound (show S.r (s e) (t e) from ⟨Walk.edge e⟩)]
    let q : Walk s t (r (s e)) (t e) := hre.symm ▸ π (t e)
    have hqA : hol A q = hol A (π (t e)) := hol_cast A _ _ _ hre.symm (π (t e))
    have hqB : hol B q = hol B (π (t e)) := hol_cast B _ _ _ hre.symm (π (t e))
    have h1 := hc (r (s e)) (Walk.append (Walk.append (π (s e)) (Walk.edge e)) (Walk.reverse q))
    simp only [hol, hqA, hqB] at h1
    show B e = ((hol A (π (s e)))⁻¹ * c (r (s e)) * hol B (π (s e)))⁻¹ * A e *
      ((hol A (π (t e)))⁻¹ * c (r (t e)) * hol B (π (t e)))
    rw [show c (r (t e)) = c (r (s e)) from congrArg c hre.symm]
    calc B e = (hol B (π (s e)))⁻¹ * (hol B (π (s e)) * B e * (hol B (π (t e)))⁻¹) *
          hol B (π (t e)) := by group
      _ = (hol B (π (s e)))⁻¹ * ((c (r (s e)))⁻¹ *
          (hol A (π (s e)) * A e * (hol A (π (t e)))⁻¹) * c (r (s e))) * hol B (π (t e)) := by
          rw [h1]
      _ = _ := by group
