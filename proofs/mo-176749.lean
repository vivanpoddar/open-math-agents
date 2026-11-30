import OMAStatements.S_mo_176749
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_176749.main) := by
  intro h
  obtain ⟨F, O, G, hFOG, -, hcnt⟩ := h Bool Bool (fun i => {i})
    (fun i => isOpen_discrete _) (by ext x; simp) 2 (by norm_num) (by simp)
  have hsub : {i : Bool | true ∈ F i} ⊆ {true} := by
    intro i hi
    have := (hFOG i).2.2.2.2.2 ((hFOG i).2.2.2.2.1 ((hFOG i).2.2.2.1 hi))
    simpa [eq_comm] using this
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 := hcnt true
  rw [Set.ncard_singleton] at h1
  omega
