import OMAStatements.S_mo_389414
import Mathlib

open OMA.S_mo_389414

namespace OMA.P_mo_389414

theorem prod_zpow' {ι : Type*} (s : Finset ι) (a : Coeff) (ha : a ≠ 0) (e : ι → ℤ) :
    ∏ i ∈ s, a ^ e i = a ^ ∑ i ∈ s, e i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ ha]

theorem sum_weight (n : ℕ) : ∑ i : Fin (n + 1), weight n i = 0 := by
  simp only [weight]
  rw [Fin.sum_univ_eq_sum_range (fun i => (n : ℤ) - 2 * (i : ℤ)) (n + 1)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h := Finset.sum_range_id_mul_two (n + 1)
  have h' : ((∑ i ∈ Finset.range (n + 1), i : ℕ) : ℤ) * 2 = ((n + 1 : ℕ) : ℤ) * (n : ℤ) := by
    exact_mod_cast h
  push_cast at h' ⊢
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  linarith

end OMA.P_mo_389414

open OMA.P_mo_389414 in
theorem OMA.solution : type_of% @OMA.S_mo_389414.main := by
  intro n
  have hX : rootQ ≠ 0 := RatFunc.X_ne_zero
  have htri : (rMatrix n).IsUpperTriangular := by
    intro out inp h
    simp only [id] at h
    simp only [rMatrix]
    rw [Finset.sum_eq_zero, mul_zero]
    intro k _
    rcases out with ⟨i', j'⟩
    rcases inp with ⟨i, j⟩
    simp only [ladderEntry]
    have hl := (Prod.Lex.lt_iff).1 h
    split_ifs with hc
    · exfalso
      simp only [Fin.lt_def, Fin.ext_iff] at hl
      change (i.val < i'.val ∨ i.val = i'.val ∧ j.val < j'.val) at hl
      change i'.val + k = i.val ∧ j.val + k = j'.val at hc
      omega
    · rfl
  rw [Matrix.det_of_isUpperTriangular htri]
  have hdiag : ∀ x : Index n, rMatrix n x x = rootQ ^ (weight n (ofLex x).1 * weight n (ofLex x).2) := by
    intro x
    simp only [rMatrix]
    rw [Finset.sum_eq_single 0, mul_right_eq_self₀]
    · left
      rcases x with ⟨i, j⟩
      simp [ladderEntry, qFactorial]
    · intro k _ hk
      rcases x with ⟨i, j⟩
      simp only [ladderEntry]
      rw [if_neg]
      change ¬ (i.val + k = i.val ∧ j.val + k = j.val)
      omega
    · intro h; simp at h
  simp_rw [hdiag]
  rw [prod_zpow' _ _ hX]
  have : ∑ x : Index n, weight n (ofLex x).1 * weight n (ofLex x).2 = 0 := by
    rw [← (Equiv.sum_comp toLex _)]
    simp only [ofLex_toLex]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, sum_weight, mul_zero, Finset.sum_const_zero]
  rw [this, zpow_zero]
