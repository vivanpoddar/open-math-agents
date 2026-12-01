import OMAStatements.S_mo_466205
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_466205.main := by
  refine ⟨Set.range ((↑) : ℤ → ℝ), ?_,
    fun x => ⟨(round x : ℝ), ⟨round x, rfl⟩, abs_sub_round x⟩⟩
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
  have hmn : m ≠ n := fun h => hne (by rw [h])
  have h1 : (1 : ℤ) ≤ |m - n| := Int.one_le_abs (sub_ne_zero.mpr hmn)
  have h2 : (1 : ℝ) ≤ |((m - n : ℤ) : ℝ)| := by exact_mod_cast h1
  push_cast at h2
  exact h2
