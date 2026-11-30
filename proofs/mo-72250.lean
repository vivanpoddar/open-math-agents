import OMAStatements.S_mo_72250
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_72250.main := by
  intro m n r s v w
  let A : Matrix (Fin m) (Fin 2) ℝ := Matrix.of fun i k =>
    if k = 0 then (if i = r then 1 else 0) else (if i = s then 1 else 0)
  let B : Matrix (Fin 2) (Fin n) ℝ := Matrix.of fun k j => if k = 0 then v j else w j
  have h : (fun i j => (if i = r then v j else 0) + (if i = s then w j else 0) :
      Matrix (Fin m) (Fin n) ℝ) = A * B := by
    funext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [A, B, Matrix.of_apply]
    by_cases hr : i = r <;> by_cases hs : i = s <;> simp [hr, hs]
  rw [h]
  calc (A * B).rank ≤ A.rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (Fin 2) := Matrix.rank_le_card_width _
    _ = 2 := by simp
