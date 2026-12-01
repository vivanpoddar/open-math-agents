import OMAStatements.S_mo_294898
import Mathlib

open Configuration OMA.S_mo_294898

theorem OMA.solution : type_of% @OMA.S_mo_294898.main := by
  intro P L _ _ _ _ _
  classical
  have hN1 : 1 < ProjectivePlane.order P L := ProjectivePlane.one_lt_order P L
  have hpos : (0 : ℝ) < (ProjectivePlane.order P L : ℝ) + 1 := by positivity
  have hr2 : (1 / Real.sqrt ((ProjectivePlane.order P L : ℝ) + 1)) ^ 2 =
      1 / ((ProjectivePlane.order P L : ℝ) + 1) := by
    rw [div_pow, one_pow, Real.sq_sqrt hpos.le]
  have hcount : ∀ l : L, (Finset.univ.filter (fun p : P => p ∈ l)).card =
      ProjectivePlane.order P L + 1 := by
    intro l
    rw [← ProjectivePlane.pointCount_eq P l, Configuration.pointCount, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  have hsq : ∀ l : L, ∑ p, vec P L l p ^ 2 = 1 := by
    intro l
    have h : ∀ p, vec P L l p ^ 2 =
        if p ∈ l then 1 / ((ProjectivePlane.order P L : ℝ) + 1) else 0 := by
      intro p
      unfold vec
      by_cases hp : p ∈ l
      · rw [if_pos hp, if_pos hp, hr2]
      · rw [if_neg hp, if_neg hp]; ring
    rw [Finset.sum_congr rfl (fun p _ => h p), ← Finset.sum_filter, Finset.sum_const, hcount,
      nsmul_eq_mul]
    push_cast
    field_simp
  have hcross : ∀ l l' : L, l ≠ l' →
      ∑ p, vec P L l p * vec P L l' p = 1 / ((ProjectivePlane.order P L : ℝ) + 1) := by
    intro l l' hl
    obtain ⟨q, hq, huniq⟩ := Configuration.HasPoints.existsUnique_point P L l l' hl
    have hfilt : Finset.univ.filter (fun p : P => p ∈ l ∧ p ∈ l') = {q} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => huniq p h, fun h => h ▸ hq⟩
    have h : ∀ p, vec P L l p * vec P L l' p =
        if p ∈ l ∧ p ∈ l' then 1 / ((ProjectivePlane.order P L : ℝ) + 1) else 0 := by
      intro p
      unfold vec
      by_cases hp : p ∈ l <;> by_cases hp' : p ∈ l'
      · rw [if_pos hp, if_pos hp', if_pos ⟨hp, hp'⟩, ← hr2, sq]
      · rw [if_pos hp, if_neg hp', if_neg (fun h => hp' h.2), mul_zero]
      · rw [if_neg hp, if_pos hp', if_neg (fun h => hp h.1), zero_mul]
      · rw [if_neg hp, if_neg hp', if_neg (fun h => hp h.1), zero_mul]
    rw [Finset.sum_congr rfl (fun p _ => h p), ← Finset.sum_filter, hfilt, Finset.sum_singleton]
  refine ⟨ProjectivePlane.card_points P L, ProjectivePlane.card_lines P L, ?_, hsq, hcross⟩
  intro l l' h
  by_contra hl
  have h1 := hcross l l' hl
  rw [← h] at h1
  have h2 := hsq l
  have h3 : ∑ p, vec P L l p * vec P L l p = ∑ p, vec P L l p ^ 2 :=
    Finset.sum_congr rfl (fun p _ => (sq _).symm)
  rw [h3, h2] at h1
  have h4 : ((ProjectivePlane.order P L : ℝ) + 1) = 1 := by
    field_simp at h1
    linarith
  have h5 : (ProjectivePlane.order P L : ℝ) = 0 := by linarith
  have h6 : ProjectivePlane.order P L = 0 := by exact_mod_cast h5
  omega
