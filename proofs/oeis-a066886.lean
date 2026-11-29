import OMAStatements.S_oeis_a066886
import Mathlib

open OMA.S_oeis_a066886

theorem OMA.solution : type_of% @OMA.S_oeis_a066886.main := by
  intro p hp σ _
  have e1 : ∑ i, entry p i (σ i) = p * ∑ i : Fin p, i.val + ∑ i : Fin p, (σ i).val + p := by
    simp only [entry, Finset.sum_add_distrib, Finset.mul_sum]
    simp
  have e2 : ∑ i : Fin p, (σ i).val = ∑ i : Fin p, i.val := Equiv.sum_comp σ (fun i => i.val)
  have e3 : (∑ i : Fin p, i.val) * 2 = p * (p - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i) p, Finset.sum_range_id_mul_two]
  rw [e1, e2]
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  rw [Nat.add_sub_cancel] at e3
  generalize (∑ i : Fin (q + 1), i.val) = s at e3
  symm
  apply Nat.div_eq_of_eq_mul_left (by norm_num)
  have h : ((q + 1) * s + s + (q + 1)) * 2 = (q + 2) * (s * 2) + 2 * (q + 1) := by ring
  rw [h, e3]
  ring
