import OMAStatements.S_arxiv_1910_04459
import Mathlib

namespace OMA.P_arxiv_1910_04459

theorem cmap_add (S : Multiset ℤ) (x : ℤ) :
    (S.map (fun y => y + 1)).count x = S.count (x - 1) := by
  have := Multiset.count_map_eq_count' (fun y : ℤ => y + 1) S (add_left_injective 1) (x - 1)
  simpa using this

theorem cmap_sub (S : Multiset ℤ) (x : ℤ) :
    (S.map (fun y => y - 1)).count x = S.count (x + 1) := by
  have := Multiset.count_map_eq_count' (fun y : ℤ => y - 1) S (sub_left_injective) (x + 1)
  simpa using this

end OMA.P_arxiv_1910_04459

open OMA.S_arxiv_1910_04459 OMA.P_arxiv_1910_04459 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_04459.main := by
  intro A B C D
  constructor
  · rintro ⟨rfl, rfl⟩
    constructor
    · refine Multiset.ext.mpr fun x => ?_
      simp only [up, down, Multiset.count_add, Multiset.count_sub, Multiset.count_inter,
        cmap_add, cmap_sub, add_sub_cancel_right]
      omega
    · refine Multiset.ext.mpr fun x => ?_
      simp only [up, down, Multiset.count_add, Multiset.count_sub, Multiset.count_inter,
        cmap_add, cmap_sub, add_sub_cancel_right]
      omega
  · rintro ⟨rfl, rfl⟩
    constructor
    · refine Multiset.ext.mpr fun x => ?_
      simp only [up, down, Multiset.count_add, Multiset.count_sub, Multiset.count_inter,
        cmap_add, cmap_sub, sub_add_cancel]
      omega
    · refine Multiset.ext.mpr fun x => ?_
      simp only [up, down, Multiset.count_add, Multiset.count_sub, Multiset.count_inter,
        cmap_add, cmap_sub, sub_add_cancel]
      omega
