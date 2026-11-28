import OMAStatements.S_oeis_a290443
import Mathlib

namespace OMA.P290443

open OMA.S_oeis_a290443

lemma m0 : motzkin 0 = 1 := by
  simp [motzkin]

lemma m1 : motzkin 1 = 1 := by
  simp [motzkin]

lemma m2 : motzkin 2 = 2 := by
  norm_num [motzkin]

lemma v1 : a 1 = 1 := by
  simp [a, m0]

lemma v2 : a 2 = 2 := by
  simp [a, m1, catalan_two]

lemma v3 : a 3 = 10 := by
  simp [a, m2, catalan_three]
  norm_num

end OMA.P290443

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a290443.main) := by
  intro h
  have h3 := h 3 (by norm_num)
  norm_num [OMA.P290443.v1, OMA.P290443.v2, OMA.P290443.v3] at h3
