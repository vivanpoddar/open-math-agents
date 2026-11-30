import OMAStatements.S_mo_82121
import Mathlib

open SimpleGraph OMA.S_mo_82121

universe u

namespace OMA.P_mo_82121

theorem lg_reach {V : Type*} (G : SimpleGraph V) {u w : V} (p : G.Walk u w) :
    ∀ (e f : G.edgeSet), u ∈ (e : Sym2 V) → w ∈ (f : Sym2 V) → G.lineGraph.Reachable e f := by
  induction p with
  | nil =>
    intro e f he hf
    by_cases h : e = f
    · rw [h]
    · exact Adj.reachable ((lineGraph_adj_iff_exists).2 ⟨h, _, he, hf⟩)
  | @cons a b c hadj p ih =>
    intro e f he hf
    let g : G.edgeSet := ⟨s(a, b), hadj⟩
    have h1 : G.lineGraph.Reachable e g := by
      by_cases h : e = g
      · rw [h]
      · exact Adj.reachable ((lineGraph_adj_iff_exists).2 ⟨h, a, he, Sym2.mem_mk_left a b⟩)
    exact h1.trans (ih g f (Sym2.mem_mk_right a b) hf)

theorem lg_connected {V : Type*} (G : SimpleGraph V) (hG : G.Connected) [Nonempty G.edgeSet] :
    G.lineGraph.Connected := by
  refine ⟨fun e f => ?_⟩
  have hx := Sym2.out_fst_mem (e : Sym2 V)
  have hy := Sym2.out_fst_mem (f : Sym2 V)
  exact lg_reach G (hG.preconnected _ _).some e f hx hy

theorem vine : ∀ (k : ℕ) {V : Type u} [Finite V] (T : SimpleGraph V), T.IsTree →
    Nat.card V = k + 1 → HasRegularVine k T := by
  intro k
  induction k with
  | zero => intros; trivial
  | succ k ih =>
    intro V _ T hT hcard
    cases k with
    | zero => exact hT
    | succ j =>
      refine ⟨hT, ?_⟩
      classical
      haveI := Fintype.ofFinite V
      have hE : Nat.card T.edgeSet = j + 2 := by
        have h1 := hT.card_edgeFinset
        rw [Nat.card_eq_fintype_card] at hcard ⊢
        rw [SimpleGraph.edgeFinset_card] at h1
        omega
      haveI : Nonempty T.edgeSet := by
        have : 0 < Nat.card T.edgeSet := by omega
        exact (Nat.card_pos_iff.1 this).1
      obtain ⟨U, hU, hUt⟩ := (lg_connected T hT.connected).exists_isTree_le
      exact ⟨U, hU, ih U hUt (by rw [hE])⟩

end OMA.P_mo_82121

theorem OMA.solution : type_of% @OMA.S_mo_82121.main := by
  intro n T hT
  have hn : 0 < n := by
    have := hT.connected.nonempty
    rcases this with ⟨i⟩
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  exact OMA.P_mo_82121.vine (n - 1) T hT (by simp; omega)
