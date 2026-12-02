import OMAStatements.S_mse_2076778
import Mathlib

open OMA.S_mse_2076778 in
theorem OMA.solution : type_of% @OMA.S_mse_2076778.main := by
  intro x y
  have uniq : ∀ z z' : Fin 5 × ℤ × ℤ, place z.1 z.2.1 z.2.2 = (x, y) →
      place z'.1 z'.2.1 z'.2.2 = (x, y) → z' = z := by
    rintro ⟨r, i, j⟩ ⟨r', i', j'⟩ h h'
    fin_cases r <;> fin_cases r' <;> simp [place, cell, Prod.ext_iff] at h h' ⊢ <;> omega
  have hm : (x + 3 * y) % 5 = 0 ∨ (x + 3 * y) % 5 = 1 ∨ (x + 3 * y) % 5 = 2 ∨
      (x + 3 * y) % 5 = 3 ∨ (x + 3 * y) % 5 = 4 := by omega
  rcases hm with h | h | h | h | h
  · refine ⟨(0, (2 * x + y) / 5, (2 * y - x) / 5), ?_, fun z hz => uniq _ z ?_ hz⟩ <;>
      simp [place, cell, Prod.ext_iff] <;> omega
  · refine ⟨(1, (2 * (x - 1) + y) / 5, (2 * y - (x - 1)) / 5), ?_, fun z hz => uniq _ z ?_ hz⟩ <;>
      simp [place, cell, Prod.ext_iff] <;> omega
  · refine ⟨(2, (2 * (x - 2) + y) / 5, (2 * y - (x - 2)) / 5), ?_, fun z hz => uniq _ z ?_ hz⟩ <;>
      simp [place, cell, Prod.ext_iff] <;> omega
  · refine ⟨(3, (2 * x + (y - 1)) / 5, (2 * (y - 1) - x) / 5), ?_, fun z hz => uniq _ z ?_ hz⟩ <;>
      simp [place, cell, Prod.ext_iff] <;> omega
  · refine ⟨(4, (2 * (x - 1) + (y - 1)) / 5, (2 * (y - 1) - (x - 1)) / 5), ?_,
      fun z hz => uniq _ z ?_ hz⟩ <;> simp [place, cell, Prod.ext_iff] <;> omega
