import OMAStatements.S_arxiv_2101_08090
import Mathlib

namespace OMA.P_arxiv_2101_08090

open Matrix

theorem symsum {n : ℕ} (f : Fin n → Fin n → ZMod 2) (hf : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j, f i j = ∑ i, f i i := by
  classical
  rw [← Finset.sum_product' (s := Finset.univ) (t := Finset.univ) (f := fun i j => f i j)]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun p : Fin n × Fin n => p.1 = p.2)]
  have hoff : ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => ¬ p.1 = p.2),
      f p.1 p.2 = 0 := by
    apply Finset.sum_involution (fun p _ => (p.2, p.1))
    · intro p _
      rw [hf p.2 p.1]
      generalize f p.1 p.2 = x
      revert x; decide
    · intro p hp _ h
      simp only [Finset.mem_filter] at hp
      apply hp.2
      have := congrArg Prod.fst h
      exact this.symm
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
      exact fun h => hp h.symm
    · intro p _; rfl
  rw [hoff, add_zero, Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  simp

theorem quad_par {n : ℕ} (N : Matrix (Fin n) (Fin n) ℤ) (hsym : N.transpose = N)
    (u : Fin n → ℤ) :
    ((u ⬝ᵥ (N *ᵥ u) : ℤ) : ZMod 2) = ∑ i, (N i i : ZMod 2) * (u i : ZMod 2) := by
  have hN : ∀ i j, N j i = N i j := fun i j => by
    have := congrFun (congrFun hsym i) j
    simpa [Matrix.transpose_apply] using this
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  push_cast
  rw [symsum (fun i j => (u i : ZMod 2) * ((N i j : ZMod 2) * (u j : ZMod 2)))]
  · apply Finset.sum_congr rfl
    intro i _
    generalize (u i : ZMod 2) = x
    generalize (N i i : ZMod 2) = y
    revert x y; decide
  · intro i j
    rw [hN i j]; ring

end OMA.P_arxiv_2101_08090

open Matrix OMA.P_arxiv_2101_08090 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2101_08090.main := by
  intro n N hsym hneg _ _ hsurj K hK
  classical
  choose w hw using fun i : Fin n => hsurj (Pi.single i 1)
  have hdot : ∀ i j, w j ⬝ᵥ (N *ᵥ w i) = 2 * w j i := by
    intro i j
    rw [hw i]
    simp [dotProduct, Pi.single_apply, mul_comm]
  have hwsym : ∀ i j, w i j = w j i := by
    intro i j
    have h3 : w j ⬝ᵥ (N *ᵥ w i) = w i ⬝ᵥ (N *ᵥ w j) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, dotProduct_comm]
    rw [hdot, hdot] at h3
    linarith
  have heven : ∀ j, (2 : ℤ) ∣ ∑ i, (-N i i - 2) * w i j := by
    intro j
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (∑ i, (-N i i - 2) * w i j) 2).mp
    exact_mod_cast h (by
      push_cast
      have hq := quad_par N hsym (w j)
      rw [hdot j j] at hq
      push_cast at hq
      have h2z : (2 : ZMod 2) = 0 := rfl
      rw [h2z, zero_mul] at hq
      rw [hq]
      apply Finset.sum_congr rfl
      intro i _
      rw [hwsym i j]
      generalize (N i i : ZMod 2) = y
      generalize (w j i : ZMod 2) = x
      revert x y; decide)
  set z : Fin n → ℤ := fun j => (∑ i, (-N i i - 2) * w i j) / 2 with hzdef
  have hz2 : ∀ j, 2 * z j = ∑ i, (-N i i - 2) * w i j := fun j => Int.mul_ediv_cancel' (heven j)
  have hNz : N *ᵥ z = fun i => -N i i - 2 := by
    have e : (2 : ℤ) • z = ∑ i, (-N i i - 2) • w i := by
      funext j; simp [hz2, Finset.sum_apply]
    have h2 : N *ᵥ ((2 : ℤ) • z) = (2 : ℤ) • fun i => -N i i - 2 := by
      rw [e, Matrix.mulVec_sum]
      simp_rw [Matrix.mulVec_smul, hw]
      funext j
      simp [Finset.sum_apply, Pi.single_apply, mul_comm]
    rw [Matrix.mulVec_smul] at h2
    funext j
    have := congrFun h2 j
    simp only [Pi.smul_apply, smul_eq_mul] at this
    linarith
  have hcast : (N.map (Int.cast : ℤ → ℚ)) *ᵥ (fun j => (z j : ℚ)) =
      fun i => (((N *ᵥ z) i : ℤ) : ℚ) := by
    funext i; simp [Matrix.mulVec, dotProduct]
  have hKz : K = fun j => (z j : ℚ) := by
    by_contra hne
    have hne' : K - (fun j => (z j : ℚ)) ≠ 0 := sub_ne_zero.mpr hne
    have hlt := hneg _ hne'
    rw [Matrix.mulVec_sub, hK, hcast, hNz, sub_self, dotProduct_zero] at hlt
    exact lt_irrefl 0 hlt
  intro i
  exact ⟨z i, by rw [hKz]⟩
