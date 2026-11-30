import OMAStatements.S_arxiv_2611_14105
import Mathlib

open Polynomial OMA.S_arxiv_2611_14105

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_14105.main := by
  intro B _ p hp r hdeg
  haveI hnt : Nontrivial B := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    have : p = 0 := Subsingleton.elim _ _
    rw [this, natDegree_zero] at hdeg; omega
  set pb := AdjoinRoot.powerBasis' hp with hpb
  set b := pb.basis with hb
  have hdim : pb.dim = r + 1 := by rw [hpb, AdjoinRoot.powerBasis'_dim, hdeg]
  refine ⟨Module.Free.of_basis b, Module.Finite.of_basis b, ?_⟩
  -- trace of powers of the root
  have htr : ∀ k : ℕ, k ≤ r → trace p hp r (AdjoinRoot.root p ^ k) = if k = r then 1 else 0 := by
    intro k hk
    have hmk : AdjoinRoot.root p ^ k = AdjoinRoot.mk p (X ^ k) := by
      rw [map_pow, AdjoinRoot.mk_X]
    rw [hmk]
    simp only [trace, LinearMap.coe_comp, Function.comp_apply, AdjoinRoot.modByMonicHom_mk]
    have hlt : degree ((X : B[X]) ^ k) < degree p := by
      rw [@degree_X_pow B _ hnt, degree_eq_natDegree hp.ne_zero, hdeg]
      exact_mod_cast Nat.lt_succ_of_le hk
    rw [(modByMonic_eq_self_iff hp).2 hlt, lcoeff_apply, coeff_X_pow]
    by_cases h : k = r
    · simp [h]
    · simp [h, Ne.symm h]
  have hbk : ∀ i : Fin pb.dim, b i = AdjoinRoot.root p ^ (i : ℕ) := by
    intro i; rw [hb, PowerBasis.basis_eq_pow]; congr 1
  set M := LinearMap.toMatrix b b.dualBasis (pairing p hp r) with hM
  have hMij : ∀ i j : Fin pb.dim, M i j = trace p hp r (AdjoinRoot.root p ^ ((j : ℕ) + i)) := by
    intro i j
    rw [hM, LinearMap.toMatrix_apply, b.dualBasis_repr, hbk, hbk, pow_add]
    rfl
  -- reverse the columns: the result is lower triangular with ones on the diagonal
  set σ : Equiv.Perm (Fin pb.dim) := Fin.revPerm with hσ
  have hM' : (M.submatrix id σ).IsLowerTriangular := by
    intro i j hij
    simp only [OrderDual.toDual_lt_toDual] at hij
    rw [Matrix.submatrix_apply, id, hMij, htr]
    · have : ((σ j : Fin pb.dim) : ℕ) = pb.dim - 1 - j := by simp [hσ, Fin.val_rev]; omega
      rw [if_neg]; rw [this]; have := j.isLt; omega
    · have : ((σ j : Fin pb.dim) : ℕ) = pb.dim - 1 - j := by simp [hσ, Fin.val_rev]; omega
      rw [this]; have := j.isLt; omega
  have hdiag : ∀ i, (M.submatrix id σ) i i = 1 := by
    intro i
    rw [Matrix.submatrix_apply, id, hMij, htr]
    · have : ((σ i : Fin pb.dim) : ℕ) = pb.dim - 1 - i := by simp [hσ, Fin.val_rev]; omega
      rw [if_pos]; rw [this]; have := i.isLt; omega
    · have : ((σ i : Fin pb.dim) : ℕ) = pb.dim - 1 - i := by simp [hσ, Fin.val_rev]; omega
      rw [this]; have := i.isLt; omega
  have hdet' : (M.submatrix id σ).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ hM']
    exact Finset.prod_eq_one (fun i _ => hdiag i)
  have hdetM : IsUnit M.det := by
    have := Matrix.det_permute' σ M
    rw [hdet'] at this
    have hm : M.det * ((Equiv.Perm.sign σ : ℤ) : B) = 1 := by rw [mul_comm, ← this]
    exact ⟨⟨M.det, ((Equiv.Perm.sign σ : ℤ) : B), hm, by rw [mul_comm]; exact hm⟩, rfl⟩
  have hMu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).2 hdetM
  have hpair : pairing p hp r = Matrix.toLin b b.dualBasis M := by
    rw [hM, Matrix.toLin_toMatrix]
  set h := Matrix.toLin b.dualBasis b M⁻¹
  have h1 : (pairing p hp r).comp h = LinearMap.id := by
    rw [hpair, ← Matrix.toLin_mul b.dualBasis b b.dualBasis, Matrix.mul_nonsing_inv _ hdetM,
      Matrix.toLin_one]
  have h2 : h.comp (pairing p hp r) = LinearMap.id := by
    rw [hpair, ← Matrix.toLin_mul b b.dualBasis b, Matrix.nonsing_inv_mul _ hdetM, Matrix.toLin_one]
  refine ⟨fun x y hxy => ?_, fun y => ⟨h y, ?_⟩⟩
  · have := congrArg h hxy
    simpa [← LinearMap.comp_apply, h2] using this
  · have := LinearMap.congr_fun h1 y
    simpa using this
