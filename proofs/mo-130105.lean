import OMAStatements.S_mo_130105
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_130105.main := by
  rintro n x y ⟨j, hj, hrest⟩
  have hx := (Finset.add_sum_erase Finset.univ x (Finset.mem_univ j)).symm
  have hy := (Finset.add_sum_erase Finset.univ y (Finset.mem_univ j)).symm
  have he : ∑ i ∈ Finset.univ.erase j, x i = ∑ i ∈ Finset.univ.erase j, y i :=
    Finset.sum_congr rfl (fun i hi => hrest i (Finset.ne_of_mem_erase hi))
  rw [hx, hy, he]
  rcases hj with h | h <;> rw [h] <;> omega
