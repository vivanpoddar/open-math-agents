import OMAStatements.S_mo_406751
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_406751.main := by
  intro n π S
  rw [Multiset.map_id']
  constructor
  · intro h
    rw [← Finset.val_inj, Finset.image_val, ← h, Multiset.dedup_eq_self.2 S.nodup]
  · intro h
    have h1 : S.val.map π = (S.map π.toEmbedding).val := by rw [Finset.map_val]; rfl
    rw [h1, Finset.map_eq_image, Equiv.coe_toEmbedding, h]
