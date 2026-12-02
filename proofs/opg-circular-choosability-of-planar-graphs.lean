import OMAStatements.S_opg_circular_choosability_of_planar_graphs
import Mathlib

theorem OMA.solution : type_of% @OMA.S_opg_circular_choosability_of_planar_graphs.main := by
  constructor
  · intro p L hL
    classical
    have c0 := hL 0
    have c1 := hL 1
    have c2 := hL 2
    have c3 := hL 3
    obtain ⟨a, ha⟩ : (L 0).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨b, hb⟩ : ((L 1).erase a).Nonempty := Finset.card_pos.mp (by
      have := Finset.pred_card_le_card_erase (s := L 1) (a := a); omega)
    obtain ⟨c, hc⟩ : (((L 2).erase a).erase b).Nonempty := Finset.card_pos.mp (by
      have := Finset.pred_card_le_card_erase (s := L 2) (a := a)
      have := Finset.pred_card_le_card_erase (s := (L 2).erase a) (a := b); omega)
    obtain ⟨d, hd⟩ : ((((L 3).erase a).erase b).erase c).Nonempty := Finset.card_pos.mp (by
      have := Finset.pred_card_le_card_erase (s := L 3) (a := a)
      have := Finset.pred_card_le_card_erase (s := (L 3).erase a) (a := b)
      have := Finset.pred_card_le_card_erase (s := ((L 3).erase a).erase b) (a := c); omega)
    simp only [Finset.mem_erase] at hb hc hd
    refine ⟨![a, b, c, d], ?_, ?_⟩
    · intro v
      fin_cases v
      · exact ha
      · exact hb.2
      · exact hc.2.2
      · exact hd.2.2.2
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> grind
  · rintro ⟨c, hc⟩
    have := Fintype.card_le_of_injective c hc
    simp at this
