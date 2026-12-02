import OMAStatements.S_arxiv_2005_07020
import Mathlib

open OMA.S_arxiv_2005_07020 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2005_07020.main := by
  intro n a b r k _
  have hid : 7 * twiceSize (runners a b r k) + 28 = 2 * squares a b r k := by
    fin_cases k <;> simp [twiceSize, runners, squares, Fin.sum_univ_seven] <;> ring
  constructor <;> intro h <;> linarith
