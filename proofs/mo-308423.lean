import OMAStatements.S_mo_308423
import Mathlib

namespace MO308423Aux

theorem tree_single (G : SimpleGraph (Fin 3)) (a : Fin 3) :
    ∃ T : SimpleGraph {u // u ∈ ({a} : Finset (Fin 3))},
      T ≤ G.induce (↑({a} : Finset (Fin 3)) : Set (Fin 3)) ∧ T.IsTree := by
  refine ⟨⊥, bot_le, ?_⟩
  rw [SimpleGraph.isTree_iff]
  refine ⟨(SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨a, by simp⟩, fun w => ?_⟩,
    SimpleGraph.isAcyclic_bot⟩
  have hw := w.2
  simp only [Finset.mem_singleton] at hw
  have : (⟨a, by simp⟩ : {u // u ∈ ({a} : Finset (Fin 3))}) = w := Subtype.ext hw.symm
  subst this
  exact SimpleGraph.Reachable.refl _

end MO308423Aux

open OMA.S_mo_308423 in
theorem OMA.solution : type_of% @OMA.S_mo_308423.main := by
  refine ⟨3, SimpleGraph.pathGraph 3, {0, 2}, {1}, by decide, ?_, ?_⟩
  · rintro ⟨U, V, hAU, hBV, hUV, ⟨T, hT, hTree⟩, _⟩
    have h1V : (1 : Fin 3) ∈ V := hBV (by simp)
    have h1U : (1 : Fin 3) ∉ U := fun h => Finset.disjoint_left.mp hUV h h1V
    have h0 : (0 : Fin 3) ∈ U := hAU (by simp)
    have h2 : (2 : Fin 3) ∈ U := hAU (by simp)
    have hbot : T = ⊥ := by
      apply le_bot_iff.mp
      refine le_trans hT ?_
      intro u v huv
      exfalso
      rw [SimpleGraph.induce_adj, SimpleGraph.pathGraph_adj] at huv
      have hu : ((u : Fin 3)).val ≠ 1 := fun h => h1U (by
        have e : (u : Fin 3) = 1 := Fin.ext h
        rw [← e]; exact u.2)
      have hv : ((v : Fin 3)).val ≠ 1 := fun h => h1U (by
        have e : (v : Fin 3) = 1 := Fin.ext h
        rw [← e]; exact v.2)
      have hu' := (u : Fin 3).isLt
      have hv' := (v : Fin 3).isLt
      omega
    subst hbot
    have hr := hTree.connected.preconnected ⟨0, h0⟩ ⟨2, h2⟩
    rw [SimpleGraph.reachable_bot] at hr
    have h02 := congrArg Subtype.val hr
    change (0 : Fin 3) = 2 at h02
    exact absurd h02 (by decide)
  · intro A' hA' B' hB' hcard
    have hB'c : B'.card ≤ 1 := by simpa using Finset.card_le_card hB'
    obtain ⟨a, haA, hA'a⟩ : ∃ a ∈ ({0, 2} : Finset (Fin 3)), A' ⊆ {a} := by
      rcases Nat.lt_or_ge A'.card 1 with h | h
      · refine ⟨0, by simp, ?_⟩
        have hA0 : A' = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [hA0]
        exact Finset.empty_subset _
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (show A'.card = 1 by omega)
        exact ⟨a, hA' (by simp [ha]), by simp [ha]⟩
    refine ⟨{a}, {1}, hA'a, hB', ?_, MO308423Aux.tree_single _ a, MO308423Aux.tree_single _ 1⟩
    rw [Finset.disjoint_singleton]
    intro h
    rw [h] at haA
    revert haA
    decide
