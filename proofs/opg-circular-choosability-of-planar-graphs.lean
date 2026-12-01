import OMAStatements.S_opg_circular_choosability_of_planar_graphs
import Mathlib

namespace OMACirc

lemma pick {p : ℕ} (S : Finset (Fin p)) (T : Finset (Fin p)) (h : T.card < S.card) :
    ∃ x ∈ S, x ∉ T := by
  by_contra hc
  simp only [not_exists, not_and, not_not] at hc
  exact absurd (Finset.card_le_card hc) (by omega)

end OMACirc

theorem OMA.solution : type_of% @OMA.S_opg_circular_choosability_of_planar_graphs.main := by
  refine ⟨?_, ?_⟩
  · intro p L hL
    obtain ⟨a, ha, -⟩ := OMACirc.pick (L 0) ∅ (by rw [Finset.card_empty]; have := hL 0; omega)
    obtain ⟨b, hb, hb'⟩ := OMACirc.pick (L 1) {a} (by rw [Finset.card_singleton]; have := hL 1; omega)
    obtain ⟨c, hc, hc'⟩ := OMACirc.pick (L 2) {a, b}
      (by have := hL 2; have := Finset.card_le_two (a := a) (b := b); omega)
    obtain ⟨d, hd, hd'⟩ := OMACirc.pick (L 3) {a, b, c}
      (by have := hL 3; have := Finset.card_le_three (a := a) (b := b) (c := c); omega)
    simp only [Finset.mem_singleton, Finset.mem_insert] at hb' hc' hd'
    refine ⟨![a, b, c, d], ?_, ?_⟩
    · intro v; fin_cases v <;> simpa
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · rintro ⟨c, hc⟩
    have := Fintype.card_le_of_injective c hc
    simp at this
