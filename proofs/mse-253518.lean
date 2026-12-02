import OMAStatements.S_mse_253518
import Mathlib

open OMA.S_mse_253518 in
theorem OMA.solution : type_of% @OMA.S_mse_253518.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨x, y⟩
    simp only [lower, upper, square, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨h1, h2, h3, h4⟩
      by_cases h : x + y ≤ 1
      · exact Or.inl ⟨h1, h3, h⟩
      · exact Or.inr ⟨h2, h4, by linarith⟩
  · ext ⟨x, y⟩
    simp only [upper, lower, halfTurn, Set.mem_setOf_eq, Set.mem_image, Prod.exists,
      Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨1 - x, 1 - y, ⟨by linarith, by linarith, by linarith⟩, by ring, by ring⟩
    · rintro ⟨a, b, ⟨h1, h2, h3⟩, rfl, rfl⟩
      refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨x, y⟩
    constructor
    · intro h
      simp only [diamond, Set.mem_setOf_eq] at h
      rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
      · refine ⟨0, (x, y), ?_, ?_⟩
        · simp only [lower, Set.mem_setOf_eq]
          rw [abs_of_nonneg hx, abs_of_nonneg hy] at h
          exact ⟨hx, hy, h⟩
        · simp [rotate]
      · refine ⟨3, (-y, x), ?_, ?_⟩
        · simp only [lower, Set.mem_setOf_eq]
          rw [abs_of_nonneg hx, abs_of_nonpos hy] at h
          refine ⟨?_, ?_, ?_⟩ <;> linarith
        · simp [rotate]
      · refine ⟨1, (y, -x), ?_, ?_⟩
        · simp only [lower, Set.mem_setOf_eq]
          rw [abs_of_nonpos hx, abs_of_nonneg hy] at h
          refine ⟨?_, ?_, ?_⟩ <;> linarith
        · simp [rotate]
      · refine ⟨2, (-x, -y), ?_, ?_⟩
        · simp only [lower, Set.mem_setOf_eq]
          rw [abs_of_nonpos hx, abs_of_nonpos hy] at h
          refine ⟨?_, ?_, ?_⟩ <;> linarith
        · simp [rotate]
    · rintro ⟨i, ⟨a, b⟩, ⟨h1, h2, h3⟩, he⟩
      simp only at h1 h2 h3
      simp only [diamond, Set.mem_setOf_eq]
      fin_cases i <;> simp [rotate] at he <;> obtain ⟨rfl, rfl⟩ := he <;>
        simp only [abs_neg, abs_of_nonneg h1, abs_of_nonneg h2] <;> linarith
  · rintro ⟨x, y⟩ i j hx hy ⟨⟨a, b⟩, ⟨h1, h2, h3⟩, he⟩ ⟨⟨c, d⟩, ⟨h4, h5, h6⟩, he'⟩
    simp only at hx hy h1 h2 h3 h4 h5 h6
    fin_cases i <;> fin_cases j <;> simp [rotate] at he he' <;>
      obtain ⟨e1, e2⟩ := he <;> obtain ⟨e3, e4⟩ := he' <;>
      first
        | rfl
        | exact absurd (by linarith : x = 0) hx
        | exact absurd (by linarith : y = 0) hy
