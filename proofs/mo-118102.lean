import OMAStatements.S_mo_118102
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_118102.main := by
  intro G _ C hC hi g h
  haveI : C.Normal := ⟨fun n hn g => by
    have := hC hn
    rw [Subgroup.mem_center_iff] at this
    rw [this g, mul_inv_cancel_right]; exact hn⟩
  refine ⟨Subgroup.pow_index_mem C g, ?_⟩
  haveI : (Subgroup.center G).FiniteIndex := ⟨by
    have := Subgroup.index_dvd_of_le hC
    intro h0; rw [h0] at this; exact hi (zero_dvd_iff.mp this)⟩
  have hmul : (g * h) ^ (Subgroup.center G).index =
      g ^ (Subgroup.center G).index * h ^ (Subgroup.center G).index := by
    have := congrArg Subtype.val (map_mul (MonoidHom.transferCenterPow G) g h)
    rw [Subgroup.coe_mul, MonoidHom.transferCenterPow_apply, MonoidHom.transferCenterPow_apply,
      MonoidHom.transferCenterPow_apply] at this
    exact this
  rw [← Subgroup.relIndex_mul_index hC, mul_comm, pow_mul, pow_mul, pow_mul, hmul]
  have hc : Commute (g ^ (Subgroup.center G).index) (h ^ (Subgroup.center G).index) := by
    have := (Subgroup.center G).pow_index_mem g
    rw [Subgroup.mem_center_iff] at this
    exact (this _).symm
  exact hc.mul_pow _
