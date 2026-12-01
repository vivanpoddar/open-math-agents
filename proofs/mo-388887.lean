import OMAStatements.S_mo_388887
import Mathlib

namespace OMA.P_mo_388887

open OMA.S_mo_388887

theorem two_smul_F (x : F) : 2 • x = 0 := by
  fin_cases x <;> decide

theorem realized_zero (f : F →+ F) (h : Realized f) : f = 0 := by
  obtain ⟨B, _, i, q, hi, hq, hker, hb⟩ := h
  have h4 : ∀ b : B, 4 • b = 0 := by
    intro b
    have hk : 2 • b ∈ q.ker := by
      rw [AddMonoidHom.mem_ker, map_nsmul, two_smul_F]
    rw [hker] at hk
    obtain ⟨c, hc⟩ := hk
    have : (4 : ℕ) • b = 2 • (2 • b) := by rw [← mul_nsmul]
    rw [this, ← hc, ← map_nsmul, two_smul_F, map_zero]
  ext x
  obtain ⟨b, rfl⟩ := hq x
  have := hb b
  rw [h4 b, ← map_zero i] at this
  have := hi this
  simp only [AddMonoidHom.zero_apply]
  exact this

end OMA.P_mo_388887

open OMA.S_mo_388887 OMA.P_mo_388887 in
theorem OMA.solution : type_of% @OMA.S_mo_388887.main := by
  refine ⟨realized_zero, fun h => ?_⟩
  have h0 := realized_zero _ h
  have := congrArg (fun g : F →+ F => g 1) h0
  simp at this
