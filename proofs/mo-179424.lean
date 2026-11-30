import OMAStatements.S_mo_179424
import Mathlib

open OMA.S_mo_179424 in
theorem OMA.solution : type_of% @OMA.S_mo_179424.main := by
  intro p hp
  haveI := Fact.mk hp
  have hp0 : 0 < p := hp.pos
  have hinj : ∀ u v : ℕ, u < p → v < p → (u : ZMod p) = v → u = v := by
    intro u v hu hv h
    rw [ZMod.natCast_eq_natCast_iff'] at h
    rwa [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at h
  refine ⟨?_, ?_, ?_⟩
  · unfold points
    rw [Finset.card_image_of_injective _ (fun u v h => (Prod.mk.inj h).1), Finset.card_range]
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨Finset.mem_range.mp hx, Nat.mod_lt _ hp0⟩
  · intro a ha b hb c hc hab hbc hca
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
    rw [Finset.mem_range] at hx hy hz
    have hxy : x ≠ y := fun h => hab (by rw [h])
    have hyz : y ≠ z := fun h => hbc (by rw [h])
    have hzx : z ≠ x := fun h => hca (by rw [h])
    intro hD
    have hcast := congrArg (Int.cast : ℤ → ZMod p) hD
    push_cast [ZMod.natCast_mod] at hcast
    have hfac : ((y : ZMod p) - x) * ((z : ZMod p) - x) * ((z : ZMod p) - y) = 0 := by
      rw [← hcast]; ring
    rcases mul_eq_zero.mp hfac with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact hxy (hinj x y hx hy (sub_eq_zero.mp h2).symm)
      · exact hzx (hinj z x hz hx (sub_eq_zero.mp h2))
    · exact hyz (hinj y z hy hz (sub_eq_zero.mp h1).symm)
