import OMAStatements.S_arxiv_1909_05456
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_05456.main := by
  intro G Ω _ _ _ _ htr P hP g
  classical
  have := htr
  have uniq : ∀ B ∈ P.parts, ∀ B' ∈ P.parts, ∀ x, x ∈ B → x ∈ B' → B = B' := by
    intro B hB B' hB' x hx hx'
    by_contra hne
    exact Finset.disjoint_left.mp (P.disjoint hB hB' hne) hx hx'
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨x0⟩⟩
  · rw [Fintype.card_eq_zero, Nat.cast_zero, div_zero]
    positivity
  · obtain ⟨B0, hB0, hx0⟩ := P.exists_mem (Finset.mem_univ x0)
    have hsize : ∀ B ∈ P.parts, B.card = B0.card := by
      intro B hB
      obtain ⟨y, hy⟩ := P.nonempty_of_mem_parts hB
      obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq G x0 y
      have hmem := hP h B0 hB0
      have e : B0.image (fun x => h • x) = B :=
        uniq _ hmem _ hB (h • x0) (Finset.mem_image_of_mem _ hx0) hy
      rw [← e, Finset.card_image_of_injective _ (MulAction.injective h)]
    have htot : Fintype.card Ω = B0.card * P.parts.card := by
      rw [← Finset.card_univ, ← P.sum_card_parts, Finset.sum_congr rfl hsize,
        Finset.sum_const, smul_eq_mul, mul_comm]
    have hfix : (Finset.univ.filter (fun x : Ω => g • x = x)).card ≤
        B0.card * (P.parts.filter (fun B => B.image (fun x => g • x) = B)).card := by
      calc _ ≤ ((P.parts.filter (fun B => B.image (fun x => g • x) = B)).biUnion id).card := by
            apply Finset.card_le_card
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            obtain ⟨B, hB, hxB⟩ := P.exists_mem (Finset.mem_univ x)
            rw [Finset.mem_biUnion]
            refine ⟨B, Finset.mem_filter.mpr ⟨hB, ?_⟩, hxB⟩
            exact uniq _ (hP g B hB) _ hB x (Finset.mem_image.mpr ⟨x, hxB, hx⟩) hxB
        _ ≤ ∑ B ∈ P.parts.filter (fun B => B.image (fun x => g • x) = B), (id B).card :=
            Finset.card_biUnion_le
        _ = _ := by
            rw [Finset.sum_congr rfl (g := fun _ => B0.card)
              (fun B hB => by simpa using hsize B (Finset.mem_filter.mp hB).1)]
            simp [mul_comm]
    have hpos : 0 < P.parts.card := Finset.card_pos.mpr ⟨B0, hB0⟩
    have hs : 0 < B0.card := Finset.card_pos.mpr ⟨x0, hx0⟩
    rw [htot, div_le_div_iff₀ (by positivity) (by positivity)]
    have hq : ((Finset.univ.filter (fun x : Ω => g • x = x)).card : ℚ) ≤
        B0.card * (P.parts.filter (fun B => B.image (fun x => g • x) = B)).card := by
      exact_mod_cast hfix
    push_cast
    calc _ ≤ (B0.card * ((P.parts.filter (fun B => B.image (fun x => g • x) = B)).card : ℚ)) *
          P.parts.card := mul_le_mul_of_nonneg_right hq (by positivity)
      _ = _ := by ring
