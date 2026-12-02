import OMAStatements.S_arxiv_2311_03234
import Mathlib

open OMA.S_arxiv_2311_03234 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2311_03234.main := by
  intro S hne hs R _ p n
  classical
  set negS : S → S := fun s => ⟨s.val.image Neg.neg, hs s.val s.property⟩ with hnegS
  have hnn : ∀ s, negS (negS s) = s := by
    intro s
    apply Subtype.ext
    simp [hnegS, Finset.image_image]
  let Φ : (Fin n → S) → (Fin n → S) := fun w i => negS (w (Fin.rev i))
  have hΦ : Function.Involutive Φ := fun w => funext fun i => by simp [Φ, hnn]
  have hexc : ∀ w, IsExcursion w → IsExcursion (Φ w) := by
    rintro w ⟨h, h0, hl, hpos, hstep⟩
    refine ⟨fun i => h (Fin.rev i), by simpa using hl, by simpa using h0, fun i => hpos _, ?_⟩
    intro i
    show h (Fin.rev i.succ) - h (Fin.rev i.castSucc) ∈ (negS (w (Fin.rev i))).val
    rw [Fin.rev_succ, Fin.rev_castSucc]
    have := hstep (Fin.rev i)
    simp only [hnegS, Finset.mem_image]
    exact ⟨_, this, by ring⟩
  have hexc' : ∀ w, IsExcursion (Φ w) ↔ IsExcursion w := fun w =>
    ⟨fun h => by simpa [hΦ w] using hexc _ h, hexc w⟩
  unfold excursionCoeff
  calc (∑ w : Fin n → S, if IsExcursion w then ∏ i, p (w i) else 0)
      = ∑ v : Fin n → S, (if IsExcursion (Φ v) then ∏ i, p (negS (Φ v i)) else 0) := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases h : IsExcursion v
        · rw [if_pos h, if_pos ((hexc' v).mpr h)]
          simp only [Φ, hnn]
          exact (Equiv.prod_comp Fin.revPerm (fun i => p (v i))).symm
        · rw [if_neg h, if_neg (fun h' => h ((hexc' v).mp h'))]
    _ = ∑ w : Fin n → S, (if IsExcursion w then ∏ i, p (negS (w i)) else 0) :=
        Equiv.sum_comp (hΦ.toPerm Φ) (fun w => if IsExcursion w then ∏ i, p (negS (w i)) else 0)
