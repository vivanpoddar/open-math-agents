import OMAStatements.S_mo_453712
import Mathlib

open OMA.S_mo_453712

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453712.main) := by
  intro h
  let v : Fin 3 → Fin 3 → ℤ := ![![1, 0, 0], ![1, 2, 0], ![1, 0, 2]]
  have hprim : ∀ i, Primitive (v i) := by
    intro i k u hku
    have h0 : v i 0 = k * u 0 := by rw [hku]; rfl
    have h1 : v i 0 = 1 := by fin_cases i <;> rfl
    rw [h1] at h0
    exact Int.eq_one_or_neg_one_of_mul_eq_one' h0.symm |>.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hdet : (Matrix.of fun r c => v c r).det ≠ 0 := by
    rw [Matrix.det_fin_three]; simp [v]
  obtain ⟨B, -, i, j, hij, hi, hj⟩ := h v hdet hprim
  have hev : ∀ c, (2 : ℤ) ∣ v i c - v j c := by
    fin_cases i <;> fin_cases j <;> intro c <;> fin_cases c <;> decide
  have h0 : (2 : ℤ) ∣ (B.mulVec (v i)) 0 - (B.mulVec (v j)) 0 := by
    rw [← Pi.sub_apply, ← Matrix.mulVec_sub]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.dvd_sum (fun c _ => Dvd.dvd.mul_left (by simpa using hev c) _)
  rw [hi, hj] at h0
  norm_num at h0
