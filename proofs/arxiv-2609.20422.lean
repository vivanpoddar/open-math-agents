import OMAStatements.S_arxiv_2609_20422
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_20422.main := by
  intro k hk M hM h1 h2
  classical
  have hlt : M.card < (Finset.Icc 1 k).card := by simp; omega
  obtain ⟨j, hj, hjM⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rw [Finset.mem_Icc] at hj
  apply Finset.card_le_card_of_injOn (fun i => if i < j then i else i - 1)
  · intro i hi
    have hi' := Finset.mem_Icc.mp (hM hi)
    have hij : i ≠ j := fun h => hjM (h ▸ hi)
    simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe, Finset.mem_biUnion,
      Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    split_ifs with h
    · exact ⟨⟨i, hi, Or.inr rfl⟩, by omega, by omega⟩
    · exact ⟨⟨i, hi, Or.inl rfl⟩, by omega, by omega⟩
  · intro a ha b hb hab
    have ha' := Finset.mem_Icc.mp (hM ha)
    have hb' := Finset.mem_Icc.mp (hM hb)
    have haj : a ≠ j := fun h => hjM (h ▸ ha)
    have hbj : b ≠ j := fun h => hjM (h ▸ hb)
    simp only at hab
    split_ifs at hab <;> omega
