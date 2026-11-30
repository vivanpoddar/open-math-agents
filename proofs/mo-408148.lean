import OMAStatements.S_mo_408148
import Mathlib

open OMA.S_mo_408148

theorem OMA.solution : type_of% @OMA.S_mo_408148.main := by
  intro R _ _
  constructor
  · intro h
    let A : Mat R := ⟨1, 1, fun _ _ => 1⟩
    let B : Mat R := ⟨1, 1, fun _ _ => 0⟩
    have hAB := h A B
    simp only [dsum, A, B, Mat.mk.injEq, true_and] at hAB
    have h00 := congrFun (congrFun (eq_of_heq hAB) 0) 0
    simp [Matrix.reindex_apply, Matrix.submatrix_apply] at h00
    have h0 : (finSumFinEquiv.symm (0 : Fin (1 + 1))) = Sum.inl 0 := by decide
    rw [h0] at h00
    simp [Matrix.fromBlocks] at h00
    exact subsingleton_of_zero_eq_one h00.symm
  · intro hs A B
    have key : ∀ (a b c d : ℕ) (X : Matrix (Fin a) (Fin b) R) (Y : Matrix (Fin c) (Fin d) R),
        a = c → b = d → (⟨a, b, X⟩ : Mat R) = ⟨c, d, Y⟩ := by
      intro a b c d X Y hac hbd
      subst hac; subst hbd
      congr 1
      ext i j
      exact Subsingleton.elim _ _
    exact key _ _ _ _ _ _ (Nat.add_comm _ _) (Nat.add_comm _ _)
