import OMAStatements.S_mo_387216
import Mathlib

open OMA.S_mo_387216 in
theorem OMA.solution : type_of% @OMA.S_mo_387216.main := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases a' <;> fin_cases b' <;> fin_cases c' <;>
      simp [str3, PX, PY, PZ, PI, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.kroneckerMap_apply, Matrix.smul_apply]
