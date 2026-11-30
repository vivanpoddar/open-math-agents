import OMAStatements.S_mo_4672
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_4672.main := by
  intro p a hp
  set q1 : ℝ[X] := p - C a with hq1
  set q2 : ℝ[X] := p + C a with hq2
  have hd1 : q1.natDegree = p.natDegree := by rw [hq1, natDegree_sub_C]
  have hd2 : q2.natDegree = p.natDegree := by rw [hq2, natDegree_add_C]
  have h1 : q1 ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hd1; omega
  have h2 : q2 ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hd2; omega
  have hsub : {x : ℝ | |p.eval x| = a} ⊆
      ((q1.roots.toFinset ∪ q2.roots.toFinset : Finset ℝ) : Set ℝ) := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    have ha : 0 ≤ a := by rw [← hx]; exact abs_nonneg _
    rw [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_coe,
      Multiset.mem_toFinset, Multiset.mem_toFinset, mem_roots h1, mem_roots h2,
      IsRoot.def, IsRoot.def, hq1, hq2, eval_sub, eval_add, eval_C]
    rcases (abs_eq ha).1 hx with h | h
    · left; rw [h]; ring
    · right; rw [h]; ring
  calc Set.ncard {x : ℝ | |p.eval x| = a}
      ≤ Set.ncard ((q1.roots.toFinset ∪ q2.roots.toFinset : Finset ℝ) : Set ℝ) :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (q1.roots.toFinset ∪ q2.roots.toFinset).card := Set.ncard_coe_finset _
    _ ≤ q1.roots.toFinset.card + q2.roots.toFinset.card := Finset.card_union_le _ _
    _ ≤ q1.roots.card + q2.roots.card :=
        add_le_add (Multiset.toFinset_card_le _) (Multiset.toFinset_card_le _)
    _ ≤ q1.natDegree + q2.natDegree := add_le_add (card_roots' _) (card_roots' _)
    _ = 2 * p.natDegree := by rw [hd1, hd2]; ring
