import OMAStatements.S_mo_67270
import Mathlib

namespace OMA.P_mo_67270

def A : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℚ :=
  fun p q => if (p.2 = 0 ∧ q.2 = 0 ∧ q.1 = p.1 + 1) ∨ (p.2 = 1 ∧ q.2 = 1 ∧ q.1 = p.1 + 2)
    then 1 else 0

lemma hdiag : ∀ i : Fin 4, ∀ r s : Fin 2, A (i, r) (i, s) = 0 := by
  unfold A
  decide +kernel

lemma hdet : ∀ i j : Fin 4,
    A (i, 0) (j, 0) * A (i, 1) (j, 1) - A (i, 0) (j, 1) * A (i, 1) (j, 0) = 0 := by
  unfold A
  decide +kernel

lemma hmul : ∀ i j : Fin 4, ∀ r s : Fin 2,
    ∑ k : Fin 4, ∑ t : Fin 2, A (i, r) (k, t) * A (j, s) (k, t) =
      if i = j ∧ r = s then 1 else 0 := by
  unfold A
  decide +kernel

end OMA.P_mo_67270

open OMA.P_mo_67270 in
theorem OMA.solution : type_of% @OMA.S_mo_67270.main := by
  refine ⟨A, A.transpose, hdiag, fun i j => ?_, ?_⟩
  · exact (Matrix.det_fin_two _).trans (hdet i j)
  · ext ⟨i, r⟩ ⟨j, s⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.transpose_apply]
    rw [hmul i j r s, Matrix.one_apply]
    simp only [Prod.mk.injEq]
