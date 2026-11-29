import OMAStatements.S_oeis_a221701
import Mathlib

open OMA.S_oeis_a221701

namespace OMA.P

lemma a5 : a 5 = 696 := by
  unfold a f
  norm_num [Nat.choose]

lemma a4 : a 4 = 160 := by
  unfold a f
  norm_num [Nat.choose]

lemma a3 : a 3 = 36 := by
  unfold a f
  norm_num [Nat.choose]

lemma a2 : a 2 = 8 := by
  unfold a f
  norm_num [Nat.choose]

end OMA.P

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a221701.main) := by
  intro h
  have h5 := h 5 (le_refl 5)
  norm_num [OMA.P.a5, OMA.P.a4, OMA.P.a3, OMA.P.a2] at h5
