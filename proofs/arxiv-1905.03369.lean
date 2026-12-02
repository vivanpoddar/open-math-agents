import OMAStatements.S_arxiv_1905_03369
import Mathlib

namespace OMA.P_arxiv_1905_03369
open OMA.S_arxiv_1905_03369

theorem miura (q : ℝ → ℝ → ℝ)
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => q p.1 p.2))
    (hm : IsMKdV q) (σ : ℝ) (hσ : σ ^ 2 = 1) :
    IsKdV (fun x t => q x t ^ 2 + σ * dx q x t) := by
  have h1 : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by
    first
    | simp
    | exact WithTop.coe_ne_zero.mpr (by decide)
    | decide
  have h2 : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    first
    | exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
    | simp
    | exact_mod_cast (le_top : ((2 : ℕ) : ℕ∞) ≤ ⊤)
    | decide
  have hFd : Differentiable ℝ (fun p : ℝ × ℝ => q p.1 p.2) := hq.differentiable h1
  have hGd : Differentiable ℝ (fderiv ℝ (fun p : ℝ × ℝ => q p.1 p.2)) :=
    (hq.fderiv_right (m := 1) (by rw [one_add_one_eq_two]; exact h2)).differentiable one_ne_zero
  have hS : ∀ z : ℝ × ℝ, IsSymmSndFDerivAt ℝ (fun p : ℝ × ℝ => q p.1 p.2) z := fun z =>
    hq.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact h2)
  have P1 : ∀ x t, HasDerivAt (fun y => q y t)
      (fderiv ℝ (fun p : ℝ × ℝ => q p.1 p.2) (x, t) ((1 : ℝ), (0 : ℝ))) x := by
    intro x t
    exact (hFd (x, t)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))
  have P2 : ∀ x t, HasDerivAt (fun s => q x s)
      (fderiv ℝ (fun p : ℝ × ℝ => q p.1 p.2) (x, t) ((0 : ℝ), (1 : ℝ))) t := by
    intro x t
    exact (hFd (x, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  have P3 : ∀ x t, HasDerivAt (fun s => fderiv ℝ (fun p : ℝ × ℝ => q p.1 p.2) (x, s) ((1 : ℝ), (0 : ℝ)))
      (fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => q p.1 p.2)) (x, t) ((0 : ℝ), (1 : ℝ))
        ((1 : ℝ), (0 : ℝ))) t := by
    intro x t
    have h := (hGd (x, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt t h
  have P4 : ∀ x t, HasDerivAt (fun y => fderiv ℝ (fun p : ℝ × ℝ => q p.1 p.2) (y, t) ((0 : ℝ), (1 : ℝ)))
      (fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => q p.1 p.2)) (x, t) ((1 : ℝ), (0 : ℝ))
        ((0 : ℝ), (1 : ℝ))) x := by
    intro x t
    have h := (hGd (x, t)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt x h
  have hdx : ∀ x t, dx q x t = fderiv ℝ (fun p : ℝ × ℝ => q p.1 p.2) (x, t) ((1 : ℝ), (0 : ℝ)) :=
    fun x t => (P1 x t).deriv
  have hdt : ∀ x t, dt q x t = fderiv ℝ (fun p : ℝ × ℝ => q p.1 p.2) (x, t) ((0 : ℝ), (1 : ℝ)) :=
    fun x t => (P2 x t).deriv
  intro x t
  -- time derivative of u
  have Ht : deriv (fun s => q x s ^ 2 + σ * dx q x s) t =
      (fderiv ℝ (fun p : ℝ × ℝ => q p.1 p.2) (x, t) ((0 : ℝ), (1 : ℝ)) * q x t +
        q x t * fderiv ℝ (fun p : ℝ × ℝ => q p.1 p.2) (x, t) ((0 : ℝ), (1 : ℝ))) +
      σ * fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => q p.1 p.2)) (x, t) ((0 : ℝ), (1 : ℝ))
        ((1 : ℝ), (0 : ℝ)) := by
    have e : (fun s => q x s ^ 2 + σ * dx q x s) =
        (fun s => q x s * q x s + σ * fderiv ℝ (fun p : ℝ × ℝ => q p.1 p.2) (x, s) ((1 : ℝ), (0 : ℝ))) := by
      funext s; rw [hdx, sq]
    rw [e]
    exact (((P2 x t).mul (P2 x t)).add ((P3 x t).const_mul σ)).deriv
  -- space derivatives, through the one-variable function f0
  obtain ⟨f0, hf0⟩ : ∃ g : ℝ → ℝ, g = fun y => q y t := ⟨_, rfl⟩
  have hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f0 := by
    rw [hf0]; exact hq.comp (contDiff_id.prodMk contDiff_const)
  have hdiff : ∀ n, Differentiable ℝ (deriv^[n] f0) := fun n =>
    (hf.iterate_deriv n).differentiable h1
  have hd0 : ∀ y, HasDerivAt f0 (deriv f0 y) y := fun y => (hdiff 0 y).hasDerivAt
  have hd1 : ∀ y, HasDerivAt (deriv f0) (deriv (deriv f0) y) y := fun y => (hdiff 1 y).hasDerivAt
  have hd2 : ∀ y, HasDerivAt (deriv (deriv f0)) (deriv (deriv (deriv f0)) y) y := fun y =>
    (hdiff 2 y).hasDerivAt
  have hd3 : ∀ y, HasDerivAt (deriv (deriv (deriv f0))) (deriv (deriv (deriv (deriv f0))) y) y :=
    fun y => (hdiff 3 y).hasDerivAt
  have hqe : ∀ y, q y t = f0 y := fun y => by rw [hf0]
  have hdxe : ∀ y, dx q y t = deriv f0 y := fun y => by rw [hf0]; rfl
  have hdxxxe : ∀ y, dxxx q y t = deriv (deriv (deriv f0)) y := fun y => by
    unfold dxxx; rw [iteratedDeriv_eq_iterate, hf0]; rfl
  have hg : (fun y => q y t ^ 2 + σ * dx q y t) = fun y => f0 y * f0 y + σ * deriv f0 y := by
    funext y; rw [hqe, hdxe, sq]
  have g1 : deriv (fun y => f0 y * f0 y + σ * deriv f0 y) =
      fun y => (deriv f0 y * f0 y + f0 y * deriv f0 y) + σ * deriv (deriv f0) y := by
    funext y; exact (((hd0 y).mul (hd0 y)).add ((hd1 y).const_mul σ)).deriv
  have g2 : deriv (fun y => (deriv f0 y * f0 y + f0 y * deriv f0 y) + σ * deriv (deriv f0) y) =
      fun y => ((deriv (deriv f0) y * f0 y + deriv f0 y * deriv f0 y) +
        (deriv f0 y * deriv f0 y + f0 y * deriv (deriv f0) y)) + σ * deriv (deriv (deriv f0)) y := by
    funext y
    exact ((((hd1 y).mul (hd0 y)).add ((hd0 y).mul (hd1 y))).add ((hd2 y).const_mul σ)).deriv
  have g3 : deriv (fun y => ((deriv (deriv f0) y * f0 y + deriv f0 y * deriv f0 y) +
        (deriv f0 y * deriv f0 y + f0 y * deriv (deriv f0) y)) + σ * deriv (deriv (deriv f0)) y) x =
      (((deriv (deriv (deriv f0)) x * f0 x + deriv (deriv f0) x * deriv f0 x) +
        (deriv (deriv f0) x * deriv f0 x + deriv f0 x * deriv (deriv f0) x)) +
       ((deriv (deriv f0) x * deriv f0 x + deriv f0 x * deriv (deriv f0) x) +
        (deriv f0 x * deriv (deriv f0) x + f0 x * deriv (deriv (deriv f0)) x))) +
      σ * deriv (deriv (deriv (deriv f0))) x := by
    exact (((((hd2 x).mul (hd0 x)).add ((hd1 x).mul (hd1 x))).add
      (((hd1 x).mul (hd1 x)).add ((hd0 x).mul (hd2 x)))).add ((hd3 x).const_mul σ)).deriv
  -- the mKdV equation along x at time t, and its x-derivative
  have hM : ∀ y, fderiv ℝ (fun p : ℝ × ℝ => q p.1 p.2) (y, t) ((0 : ℝ), (1 : ℝ)) -
      6 * (f0 y * f0 y) * deriv f0 y + deriv (deriv (deriv f0)) y = 0 := by
    intro y
    have h := hm y t
    rw [hdt, hdxe, hdxxxe, hqe, sq] at h
    exact h
  have hVd := ((P4 x t).sub ((((hd0 x).mul (hd0 x)).const_mul 6).mul (hd1 x))).add (hd3 x)
  have hV := hVd.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fun y => hM y)))
  have hsym := hS (x, t) ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ))
  -- assemble
  show deriv (fun s => q x s ^ 2 + σ * dx q x s) t -
      6 * (q x t ^ 2 + σ * dx q x t) * deriv (fun y => q y t ^ 2 + σ * dx q y t) x +
      iteratedDeriv 3 (fun y => q y t ^ 2 + σ * dx q y t) x = 0
  rw [Ht, iteratedDeriv_eq_iterate, hg]
  show _ - _ * deriv (fun y => f0 y * f0 y + σ * deriv f0 y) x +
      deriv (deriv (deriv (fun y => f0 y * f0 y + σ * deriv f0 y))) x = 0
  rw [g1, g2, g3, hqe, hdxe]
  have hMx := hM x
  simp only [Pi.mul_apply] at hV
  linear_combination (2 * f0 x) * hMx + σ * hV + σ * hsym -
    6 * deriv f0 x * deriv (deriv f0) x * hσ

end OMA.P_arxiv_1905_03369

open OMA.S_arxiv_1905_03369 OMA.P_arxiv_1905_03369 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_03369.main := by
  intro q hq hm
  constructor
  · have e : (fun x t => q x t ^ 2 - dx q x t) = fun x t => q x t ^ 2 + (-1) * dx q x t := by
      funext x t; ring
    rw [e]; exact miura q hq hm (-1) (by norm_num)
  · have e : (fun x t => q x t ^ 2 + dx q x t) = fun x t => q x t ^ 2 + 1 * dx q x t := by
      funext x t; ring
    rw [e]; exact miura q hq hm 1 (by norm_num)
