import OMAStatements.S_mo_194606
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194606.main) := by
  intro h
  have h13 := h 13 (by norm_num)
  have hc : Nat.count Nat.Prime 41 = 12 := by decide
  have hn : Nat.nth Nat.Prime 12 = 41 := by
    rw [← hc]; exact Nat.nth_count (by norm_num)
  rw [show 13 - 1 = 12 from rfl, hn] at h13
  revert h13
  decide
