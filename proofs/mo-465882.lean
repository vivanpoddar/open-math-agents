import OMAStatements.S_mo_465882
import Mathlib

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_465882.main := by
  intro k n a b A B L T kb
  have hLH : L.IsHermitian := by
    have h1 := Matrix.isHermitian_mul_conjTranspose_self A
    have h2 := Matrix.isHermitian_conjTranspose_mul_self B
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h1 h2
    exact h1.add h2
  have hTs : T.IsSymmetric := Matrix.isHermitian_iff_isSymmetric.1 hLH
  have hVW : IsCompl (LinearMap.ker T) (LinearMap.ker T)ᗮ :=
    Submodule.isCompl_orthogonal_of_hasOrthogonalProjection
  have hφV : ∀ x ∈ LinearMap.ker T, T x ∈ LinearMap.ker T := fun x hx => by
    rw [LinearMap.mem_ker.1 hx]; exact Submodule.zero_mem _
  have hφW : ∀ x ∈ (LinearMap.ker T)ᗮ, T x ∈ (LinearMap.ker T)ᗮ := by
    intro x hx
    rw [Submodule.mem_orthogonal] at hx ⊢
    intro u hu
    rw [← hTs u x, LinearMap.mem_ker.1 hu, inner_zero_left]
  have hVdim : Module.finrank ℝ (LinearMap.ker T) = n := by
    rw [Module.finrank_eq_card_basis kb, Fintype.card_fin]
  have hWdim : Module.finrank ℝ (LinearMap.ker T)ᗮ = k - n := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker T)
    rw [finrank_euclideanSpace_fin, hVdim] at h1
    omega
  let U : OrthonormalBasis (Fin (k - n)) ℝ (LinearMap.ker T)ᗮ :=
    (stdOrthonormalBasis ℝ (LinearMap.ker T)ᗮ).reindex (finCongr hWdim)
  refine ⟨U, ?_⟩
  intro C
  let F := T.restrict hφV
  let G := T.restrict hφW
  have hC : C = LinearMap.toMatrix U.toBasis U.toBasis G := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis]
    rfl
  have hF : F = 0 := LinearMap.ext fun x => Subtype.ext (LinearMap.mem_ker.1 x.2)
  have hGinj : Function.Injective G := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have h0 : T x = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 hx)
    have hxV : (x : EuclideanSpace ℝ (Fin k)) ∈ LinearMap.ker T ⊓ (LinearMap.ker T)ᗮ :=
      ⟨h0, x.2⟩
    rw [hVW.inf_eq_bot, Submodule.mem_bot] at hxV
    exact Subtype.ext hxV
  constructor
  · rw [hC, LinearMap.det_toMatrix]
    have hG : ((LinearEquiv.ofInjectiveEndo G hGinj : _ ≃ₗ[ℝ] _) :
        (LinearMap.ker T)ᗮ →ₗ[ℝ] (LinearMap.ker T)ᗮ) = G := LinearMap.ext fun _ => rfl
    have := LinearEquiv.isUnit_det' (LinearEquiv.ofInjectiveEndo G hGinj)
    rw [hG] at this
    exact this.ne_zero
  · have hTL : T.charpoly = L.charpoly := by
      show (Matrix.toEuclideanLin L).charpoly = L.charpoly
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.charpoly_toLin]
    let ψ := F.prodMap G
    let e := Submodule.prodEquivOfIsCompl _ _ hVW
    let bV := Module.Free.chooseBasis ℝ (LinearMap.ker T)
    let bW := Module.Free.chooseBasis ℝ (LinearMap.ker T)ᗮ
    let bb := bV.prod bW
    have hψ : ψ = e.symm.conj T := by
      apply bb.ext
      simp only [Module.Basis.prod_apply, LinearMap.coe_inl, LinearMap.coe_inr, LinearMap.prodMap_apply,
        LinearEquiv.conj_apply, LinearEquiv.symm_symm, Submodule.coe_prodEquivOfIsCompl,
        LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearMap.coprod_apply,
        Submodule.coe_subtype, map_add, Sum.forall, Sum.elim_inl, map_zero,
        ZeroMemClass.coe_zero, add_zero, LinearEquiv.eq_symm_apply, and_self,
        Submodule.coe_prodEquivOfIsCompl', LinearMap.coe_restrict_apply, implies_true,
        Sum.elim_inr, zero_add, e, ψ, F, G, bb]
    rw [← hTL, ← e.symm.charpoly_conj T, ← hψ, LinearMap.charpoly_prodMap, hF,
      LinearMap.charpoly_zero, hVdim, hC, LinearMap.charpoly_toMatrix]
