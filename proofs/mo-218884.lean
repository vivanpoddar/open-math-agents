import OMAStatements.S_mo_218884
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_218884.main := by
  intro n r a b hr hab h
  have hsub : Set.Icc (-r) r ⊆ ⋃ i, Set.Icc (a i) (b i) := by
    intro x hx
    obtain ⟨i, hi⟩ := h x 0 (by nlinarith [hx.1, hx.2])
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  have hm := (measure_mono (μ := volume) hsub).trans (measure_iUnion_fintype_le volume _)
  simp only [Real.volume_Icc] at hm
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.2 (hab i))] at hm
  have := (ENNReal.ofReal_le_ofReal_iff
    (Finset.sum_nonneg (fun i _ => sub_nonneg.2 (hab i)))).1 hm
  linarith
