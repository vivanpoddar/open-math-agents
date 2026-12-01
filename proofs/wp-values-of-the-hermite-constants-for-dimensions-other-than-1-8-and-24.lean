import OMAStatements.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24
import Mathlib

theorem OMA.solution : type_of% @OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24.main := by
  have hdet : |OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24.basisMatrix.det| = 2 := by
    rw [Matrix.det_fin_three]
    simp [OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24.basisMatrix]
  refine ⟨hdet, ?_, ?_, ?_⟩
  · intro u v w h
    unfold OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24.latticeNorm
    by_contra hc
    rw [not_le] at hc
    have h1 : (u+v)^2 ≤ 1 := by nlinarith [sq_nonneg (u+w), sq_nonneg (v+w)]
    have h2 : (u+w)^2 ≤ 1 := by nlinarith [sq_nonneg (u+v), sq_nonneg (v+w)]
    have h3 : (v+w)^2 ≤ 1 := by nlinarith [sq_nonneg (u+w), sq_nonneg (u+v)]
    have a1 : -1 ≤ u+v := by nlinarith
    have a2 : u+v ≤ 1 := by nlinarith
    have b1 : -1 ≤ u+w := by nlinarith
    have b2 : u+w ≤ 1 := by nlinarith
    have c1 : -1 ≤ v+w := by nlinarith
    have c2 : v+w ≤ 1 := by nlinarith
    have hu1 : -1 ≤ u := by omega
    have hu2 : u ≤ 1 := by omega
    have hv1 : -1 ≤ v := by omega
    have hv2 : v ≤ 1 := by omega
    have hw1 : -1 ≤ w := by omega
    have hw2 : w ≤ 1 := by omega
    revert hc h
    interval_cases u <;> interval_cases v <;> interval_cases w <;> norm_num
  · norm_num [OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24.latticeNorm]
  · rw [hdet]
    push_cast
    rw [div_eq_iff (by positivity), ← Real.rpow_add (by norm_num)]
    norm_num
