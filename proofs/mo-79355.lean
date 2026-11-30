import OMAStatements.S_mo_79355
import Mathlib

open OMA.S_mo_79355

namespace OMA.P_mo_79355

def res' (q : ℕ) : ℕ := ((Finset.Icc 1 q).filter (fun m => 3 * m < q ∧ m ^ (q / 2) % q = 1)).card
def nonres' (q : ℕ) : ℕ := ((Finset.Icc 1 q).filter (fun m => 3 * m < q ∧ ¬ (m ^ (q / 2) % q = 1))).card

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem key : ∀ q < 500, q.Prime → q % 4 = 3 → 3 < q → nonres' q < res' q := by
  decide +kernel

theorem sq_iff (q : ℕ) (hq : q.Prime) (m : ℕ) (h1 : 1 ≤ m) (h2 : 3 * m < q) :
    IsSquare ((m : ℕ) : ZMod q) ↔ m ^ (q / 2) % q = 1 := by
  haveI := Fact.mk hq
  have hm0 : ((m : ℕ) : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  rw [ZMod.euler_criterion q hm0, ← Nat.cast_pow]
  have hq1 : 1 < q := hq.one_lt
  rw [show (1 : ZMod q) = ((1 : ℕ) : ZMod q) by simp, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt hq1]

end OMA.P_mo_79355

theorem OMA.solution : type_of% @OMA.S_mo_79355.main := by
  intro q hq h4 h3 h500
  have e1 : resCount q = OMA.P_mo_79355.res' q := by
    classical
    unfold resCount OMA.P_mo_79355.res'
    congr 1
    apply Finset.filter_congr
    intro m hm
    simp only [Finset.mem_Icc] at hm
    constructor
    · rintro ⟨h, hs⟩; exact ⟨h, (OMA.P_mo_79355.sq_iff q hq m hm.1 h).1 hs⟩
    · rintro ⟨h, hs⟩; exact ⟨h, (OMA.P_mo_79355.sq_iff q hq m hm.1 h).2 hs⟩
  have e2 : nonresCount q = OMA.P_mo_79355.nonres' q := by
    classical
    unfold nonresCount OMA.P_mo_79355.nonres'
    congr 1
    apply Finset.filter_congr
    intro m hm
    simp only [Finset.mem_Icc] at hm
    constructor
    · rintro ⟨h, hs⟩; exact ⟨h, fun h' => hs ((OMA.P_mo_79355.sq_iff q hq m hm.1 h).2 h')⟩
    · rintro ⟨h, hs⟩; exact ⟨h, fun h' => hs ((OMA.P_mo_79355.sq_iff q hq m hm.1 h).1 h')⟩
  rw [e1, e2]
  exact OMA.P_mo_79355.key q h500 hq h4 h3
