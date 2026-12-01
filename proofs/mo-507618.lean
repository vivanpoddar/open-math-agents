import OMAStatements.S_mo_507618
import Mathlib

open OMA.S_mo_507618 Filter Topology

namespace OMA.P_mo_507618

/-- Part two: no binary product of two copies of the scalars. -/
lemma no_product (𝕜 : Type) [RCLike 𝕜] (L : Type) [NormedAddCommGroup L] [InnerProductSpace 𝕜 L]
    (p q : L →L[𝕜] 𝕜) (hp : IsContraction p) (hq : IsContraction q)
    (hfac : ∀ (f g : 𝕜 →L[𝕜] 𝕜), IsContraction f → IsContraction g →
      ∃ u : 𝕜 →L[𝕜] L, IsContraction u ∧ ∀ x, p (u x) = f x ∧ q (u x) = g x) : False := by
  have hid : IsContraction (ContinuousLinearMap.id 𝕜 𝕜) := fun x => le_refl _
  have hzero : IsContraction (0 : 𝕜 →L[𝕜] 𝕜) := fun x => by simp
  obtain ⟨u1, hu1, hu1f⟩ := hfac _ _ hid hid
  obtain ⟨u2, hu2, hu2f⟩ := hfac _ _ hid hzero
  set y := u1 1 with hy
  set w := u2 1 with hw
  have py : p y = 1 := by simpa using (hu1f 1).1
  have qy : q y = 1 := by simpa using (hu1f 1).2
  have pw : p w = 1 := by simpa using (hu2f 1).1
  have qw : q w = 0 := by simpa using (hu2f 1).2
  have ny : ‖y‖ ≤ 1 := by simpa using hu1 1
  have nw : ‖w‖ ≤ 1 := by simpa using hu2 1
  have nw1 : 1 ≤ ‖w‖ := by
    have := hp w
    rw [pw, norm_one] at this
    exact this
  set d := y - w with hd
  have pd : p d = 0 := by rw [hd, map_sub, py, pw, sub_self]
  have qd : q d = 1 := by rw [hd, map_sub, qy, qw, sub_zero]
  set R := RCLike.re (inner 𝕜 w d) with hR
  set D := ‖d‖ ^ 2 with hD
  have hD0 : 0 ≤ D := by positivity
  have key : ∀ t : ℝ, 0 ≤ 2 * t * R + t ^ 2 * D := by
    intro t
    have h1 : 1 ≤ ‖w + (t : 𝕜) • d‖ := by
      have := hp (w + (t : 𝕜) • d)
      rw [map_add, map_smul, pw, pd, smul_zero, add_zero, norm_one] at this
      exact this
    have h2 : ‖w + (t : 𝕜) • d‖ ^ 2 = ‖w‖ ^ 2 + 2 * (t * R) + t ^ 2 * D := by
      rw [@norm_add_sq 𝕜, inner_smul_right, norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs]
      simp only [hR, hD, RCLike.re_ofReal_mul]
    have h3 : 1 ≤ ‖w + (t : 𝕜) • d‖ ^ 2 := by nlinarith
    nlinarith
  have hR0 : R = 0 := by
    have := key (-R / (D + 1))
    have hpos : 0 < D + 1 := by linarith
    have e : 2 * (-R / (D + 1)) * R + (-R / (D + 1)) ^ 2 * D = -R ^ 2 * (D + 2) / (D + 1) ^ 2 := by
      field_simp
      ring
    rw [e] at this
    have h4 : 0 ≤ -R ^ 2 * (D + 2) := by
      have hp2 : 0 < (D + 1) ^ 2 := by positivity
      have := (le_div_iff₀ hp2).1 this
      linarith
    nlinarith [sq_nonneg R]
  have hy2 : ‖y‖ ^ 2 = ‖w‖ ^ 2 + D := by
    have : y = w + d := by rw [hd]; abel
    rw [this, @norm_add_sq 𝕜, ← hR, hR0]
    ring
  have hy1 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
  have hw1 : 1 ≤ ‖w‖ ^ 2 := by nlinarith
  have hD' : D = 0 := by linarith
  have hd0 : d = 0 := by
    have : ‖d‖ = 0 := by
      have := pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 (hD.symm.trans hD')
      exact this
    exact norm_eq_zero.1 this
  rw [hd0, map_zero] at qd
  exact zero_ne_one qd

section limit

variable (𝕜 : Type) [RCLike 𝕜] {ι : Type} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  (H : ι → Type) [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
  (T : ∀ (i j : ι), i ≤ j → H j →L[𝕜] H i)

/-- Compatible bounded families. -/
def compat : Submodule 𝕜 (lp (fun i => H i) ⊤) where
  carrier := {x | ∀ i j (h : i ≤ j), T i j h (x j) = x i}
  add_mem' := by
    intro x y hx hy i j h
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    rw [lp.coeFn_add, Pi.add_apply, Pi.add_apply, map_add, hx, hy]
  zero_mem' := by
    intro i j h
    simp [lp.coeFn_zero]
  smul_mem' := by
    intro c x hx i j h
    simp only [Set.mem_setOf_eq] at hx ⊢
    rw [lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, map_smul, hx]

end limit

end OMA.P_mo_507618

open OMA.P_mo_507618 in
theorem OMA.solution : type_of% @OMA.S_mo_507618.main := by
  intro 𝕜 _
  refine ⟨?_, fun ⟨L, _, _, p, q, hp, hq, hfac⟩ => no_product 𝕜 L p q hp hq hfac⟩
  intro ι _ _ _ H _ _ T hT hTid hTcomp
  let C := compat 𝕜 H T
  have hmono : ∀ x : C, Monotone (fun i => ‖(x : lp (fun i => H i) ⊤) i‖) := by
    intro x i j h
    have := x.2 i j h
    simp only at this ⊢
    rw [← this]
    exact hT i j h _
  have htend : ∀ x : C, Tendsto (fun i => ‖(x : lp (fun i => H i) ⊤) i‖) atTop (𝓝 ‖x‖) := by
    intro x
    have hb : BddAbove (Set.range fun i => ‖(x : lp (fun i => H i) ⊤) i‖) :=
      ⟨‖(x : lp (fun i => H i) ⊤)‖, by
        rintro _ ⟨i, rfl⟩
        exact lp.norm_apply_le_norm ENNReal.top_ne_zero _ i⟩
    have h := tendsto_atTop_ciSup (hmono x) hb
    rwa [← lp.norm_eq_ciSup] at h
  have hpar : ∀ x y : C, ‖x + y‖ * ‖x + y‖ + ‖x - y‖ * ‖x - y‖ = 2 * (‖x‖ * ‖x‖ + ‖y‖ * ‖y‖) := by
    intro x y
    have h1 := ((htend (x + y)).mul (htend (x + y))).add ((htend (x - y)).mul (htend (x - y)))
    have h2 := (((htend x).mul (htend x)).add ((htend y).mul (htend y))).const_mul 2
    refine tendsto_nhds_unique h1 (h2.congr fun i => ?_)
    simp only [Submodule.coe_add, Submodule.coe_sub, lp.coeFn_add, lp.coeFn_sub, Pi.add_apply,
      Pi.sub_apply]
    have hpl := parallelogram_law_with_norm 𝕜 ((x : lp (fun i => H i) ⊤) i)
      ((y : lp (fun i => H i) ⊤) i)
    simp only [sq] at hpl
    exact hpl.symm
  letI : InnerProductSpace 𝕜 C := InnerProductSpace.ofNorm (E := C) 𝕜 hpar
  let π : ∀ i, C →L[𝕜] H i := fun i => (lp.evalCLM 𝕜 (fun i => H i) ⊤ i).comp C.subtypeL
  have hπ : ∀ i (x : C), π i x = (x : lp (fun i => H i) ⊤) i := fun i x => rfl
  refine ⟨C, inferInstance, inferInstance, π, ?_, ?_, ?_, ?_⟩
  · intro hcomplete
    have hclosed : IsClosed (C : Set (lp (fun i => H i) ⊤)) := by
      have : (C : Set (lp (fun i => H i) ⊤)) =
          ⋂ i, ⋂ j, ⋂ (h : i ≤ j), {x | T i j h (x j) = x i} := by
        ext x
        simp only [Set.mem_iInter, Set.mem_setOf_eq]
        exact Iff.rfl
      rw [this]
      refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun h => ?_
      exact isClosed_eq ((T i j h).continuous.comp (lp.evalCLM 𝕜 (fun i => H i) ⊤ j).continuous)
        (lp.evalCLM 𝕜 (fun i => H i) ⊤ i).continuous
    exact hclosed.completeSpace_coe
  · intro i x
    rw [hπ]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero _ i
  · intro i j h x
    rw [hπ, hπ]
    exact x.2 i j h
  · intro X _ _ f hf hfc
    let uL : X →ₗ[𝕜] C :=
      { toFun := fun x => ⟨⟨fun i => f i x, memℓp_infty ⟨‖x‖, by
            rintro _ ⟨i, rfl⟩
            exact hf i x⟩⟩, fun i j h => hfc i j h x⟩
        map_add' := fun x y => by
          apply Subtype.ext
          apply lp.ext
          funext i
          show f i (x + y) = f i x + f i y
          exact map_add _ _ _
        map_smul' := fun c x => by
          apply Subtype.ext
          apply lp.ext
          funext i
          show f i (c • x) = c • f i x
          exact map_smul _ _ _ }
    have hbound : ∀ x, ‖uL x‖ ≤ 1 * ‖x‖ := by
      intro x
      rw [one_mul]
      exact lp.norm_le_of_forall_le (norm_nonneg x) fun i => hf i x
    let u : X →L[𝕜] C := uL.mkContinuous 1 hbound
    refine ⟨u, ⟨fun x => by
      have := hbound x
      rw [one_mul] at this
      exact this, fun i x => rfl⟩, ?_⟩
    rintro u' ⟨-, hu'⟩
    ext x i
    exact hu' i x
