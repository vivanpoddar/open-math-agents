import OMAStatements.S_mo_362406
import Mathlib

namespace OMA.P_mo_362406

open OMA.S_mo_362406

def p0 : Equiv.Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩
def p1 : Equiv.Perm (Fin 3) := ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩
def p2 : Equiv.Perm (Fin 3) := ⟨![0, 1, 2], ![0, 1, 2], by decide, by decide⟩
def p3 : Equiv.Perm (Fin 3) := ⟨![2, 1, 0], ![2, 1, 0], by decide, by decide⟩
def p4 : Equiv.Perm (Fin 3) := ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩
def p5 : Equiv.Perm (Fin 3) := ⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩

def idx (σ : Equiv.Perm (Fin 3)) : Fin 6 :=
  if σ = p0 then 0 else if σ = p1 then 1 else if σ = p2 then 2 else
  if σ = p3 then 3 else if σ = p4 then 4 else 5

def e0 : Fin 6 ≃ Equiv.Perm (Fin 3) where
  toFun := ![p0, p1, p2, p3, p4, p5]
  invFun := idx
  left_inv := by decide
  right_inv := by decide

theorem transport (N : ℕ) (hN : N = 6) (g h : Equiv.Perm (Fin 3)) :
    J (cayleyPerm ((finCongr hN).trans e0) g) (cayleyPerm ((finCongr hN).trans e0) h) =
      J (cayleyPerm e0 g) (cayleyPerm e0 h) := by
  subst hN
  rfl

theorem c1 : (X (cayleyPerm e0 p3) ∩ X (cayleyPerm e0 p2)).card = 0 := by decide +kernel

theorem c2 : (X (cayleyPerm e0 (p3 * p4)) ∩ X (cayleyPerm e0 (p2 * p4))).card = 8 := by
  decide +kernel

theorem c3 : (X (cayleyPerm e0 (p3 * p4)) ∪ X (cayleyPerm e0 (p2 * p4))).card = 22 := by
  decide +kernel

end OMA.P_mo_362406

open OMA.S_mo_362406 OMA.P_mo_362406 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362406.main) := by
  intro hmain
  have h6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl
  obtain ⟨h1, -⟩ := hmain (Equiv.Perm (Fin 3)) ((finCongr h6).trans e0) p3 p2 p4
  rw [transport _ h6, transport _ h6] at h1
  unfold J at h1
  rw [c1, c2, c3] at h1
  norm_num at h1
