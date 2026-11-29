import OMAStatements.S_mo_286821
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_286821.main := by
  first
  | (intros; rfl)
  | (intros; exact ⟨_, rfl⟩)
  | (intros; exact Nat.zero_le _)
  | (intros; trivial)
  | decide
  | (intros; simp_all)
  | (intros; omega)
  | (intros; norm_num)
  | (intros; positivity)
