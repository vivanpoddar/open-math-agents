import OMAStatements.S_arxiv_2005_03128
import Mathlib

namespace OMA.H2005

open Polynomial OMA.S_arxiv_2005_03128

lemma coef (r : ℤ) (k : ℕ) :
    (k.factorial : ℤ) * Ring.choose r k = (descPochhammer ℤ k).eval r := by
  rw [eval_eq_smeval, Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]

lemma step (r : ℤ) (k : ℕ) :
    (descPochhammer ℤ (k + 1)).eval r = r * (descPochhammer ℤ k).eval (r - 1) := by
  rw [descPochhammer_succ_left]
  simp [eval_comp]

lemma dM_mono (a c : ℤ) (m : ℕ) :
    dM a (C c * X ^ m) = C (c * ((m : ℤ) + a)) * X ^ (m + 1) := by
  unfold dM d
  rcases m with _ | j
  · simp [map_mul]
    ring
  · rw [derivative_C_mul_X_pow]
    simp only [map_mul, map_add, map_natCast, Nat.add_sub_cancel]
    push_cast
    ring

end OMA.H2005

open Polynomial OMA.S_arxiv_2005_03128 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2005_03128.main := by
  intro a ℓ k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, OMA.H2005.dM_mono, OMA.H2005.coef, OMA.H2005.coef,
      OMA.H2005.step]
    have e1 : ((ℓ : ℤ) + ((k + 1 : ℕ) : ℤ) + a - 1 - 1) = (ℓ : ℤ) + (k : ℤ) + a - 1 := by
      push_cast; ring
    rw [e1, show ℓ + (k + 1) = ℓ + k + 1 by omega]
    congr 2
    push_cast
    ring
