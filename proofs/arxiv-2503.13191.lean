import OMAStatements.S_arxiv_2503_13191
import Mathlib

namespace OMA.P_arxiv_2503_13191

theorem key (H0 H1 Z f0 f1 : ℝ) (hZ : 0 < Z) :
    (Real.exp H0 / Z + Real.exp H1 / Z) *
        (1 / (1 + Real.exp (-(H1 - H0))) * (f1 - f0) + f0) -
      Real.exp H0 / Z * f0 - Real.exp H1 / Z * f1 = 0 := by
  have h : Real.exp (-(H1 - H0)) = Real.exp H0 / Real.exp H1 := by rw [neg_sub, Real.exp_sub]
  rw [h]
  have e0 := Real.exp_pos H0
  have e1 := Real.exp_pos H1
  field_simp
  ring

end OMA.P_arxiv_2503_13191

open OMA.S_arxiv_2503_13191 OMA.P_arxiv_2503_13191 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2503_13191.main := by
  intro E _ _ d β s f
  simp only [steinOp, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro m _
  set H : (E → Bool) → ℝ := fun y => ∑ i, β i * s y i with hH
  set Z : ℝ := ∑ y : E → Bool, Real.exp (H y) with hZdef
  have hZ : 0 < Z := Finset.sum_pos (fun y _ => Real.exp_pos _) Finset.univ_nonempty
  have hp : ∀ y, ergmDensity β s y = Real.exp (H y) / Z := fun y => rfl
  have hD : ∀ y : E → Bool, ∑ i, β i * (s (Function.update y m true) i -
      s (Function.update y m false) i) =
      H (Function.update y m true) - H (Function.update y m false) := by
    intro y
    simp only [hH, ← Finset.sum_sub_distrib, mul_sub]
  set T : (E → Bool) → ℝ := fun x => ergmDensity β s x *
    (sigmoid (∑ i, β i * (s (Function.update x m true) i - s (Function.update x m false) i)) *
      (f (Function.update x m true) - f (Function.update x m false)) +
        f (Function.update x m false) - f x) with hT
  let fl : (E → Bool) → (E → Bool) := fun x => Function.update x m (!x m)
  have hinv : Function.Involutive fl := by
    intro x
    simp only [fl, Function.update_self, Bool.not_not, Function.update_idem, Function.update_eq_self]
  have hu : ∀ x (b : Bool), Function.update (fl x) m b = Function.update x m b := by
    intro x b
    simp only [fl, Function.update_idem]
  have hpair : ∀ x, T x + T (fl x) = 0 := by
    intro x
    simp only [hT, hu, hD, hp, sigmoid]
    cases hx : x m
    · have h0 : Function.update x m false = x := by
        rw [← hx]; exact Function.update_eq_self m x
      have h1 : fl x = Function.update x m true := by simp only [fl, hx, Bool.not_false]
      rw [h1, h0]
      have := key (H x) (H (Function.update x m true)) Z (f x) (f (Function.update x m true)) hZ
      linarith
    · have h1 : Function.update x m true = x := by
        rw [← hx]; exact Function.update_eq_self m x
      have h0 : fl x = Function.update x m false := by simp only [fl, hx, Bool.not_true]
      rw [h0, h1]
      have := key (H (Function.update x m false)) (H x) Z (f (Function.update x m false)) (f x) hZ
      linarith
  have hsum : ∑ x, T (fl x) = ∑ x, T x := Equiv.sum_comp (hinv.toPerm fl) T
  have h2 : ∑ x, (T x + T (fl x)) = 0 := Finset.sum_eq_zero (fun x _ => hpair x)
  rw [Finset.sum_add_distrib, hsum] at h2
  show ∑ x, T x = 0
  linarith
