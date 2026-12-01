import OMAStatements.S_mo_137321
import Mathlib

namespace OMA.P_mo_137321

open Matrix OMA.S_mo_137321

theorem real_of_int {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (x : Fin n → ℤ)
    (hx : feasible A b x) : (fun i => (x i : ℝ)) ∈ realPoints A b := by
  intro i
  have h := hx i
  have : (A.map (Int.cast : ℤ → ℝ) *ᵥ (fun j => (x j : ℝ))) i = (((A *ᵥ x) i : ℤ) : ℝ) := by
    simp [Matrix.mulVec, dotProduct]
  rw [this]
  exact_mod_cast h

theorem mulVec_mono {m n : ℕ} (U : Matrix (Fin n) (Fin m) ℝ) (hU : ∀ i j, 0 ≤ U i j)
    (v w : Fin m → ℝ) (hvw : ∀ j, v j ≤ w j) (i : Fin n) : (U *ᵥ v) i ≤ (U *ᵥ w) i := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hvw j) (hU i j))

end OMA.P_mo_137321

open Matrix OMA.S_mo_137321 OMA.P_mo_137321 in
theorem OMA.solution : type_of% @OMA.S_mo_137321.main := by
  intro m n A b
  refine ⟨fun B hB => ?_, fun hb => ?_, fun B U V hUV hU hV hb => ?_⟩
  · constructor
    · intro hs
      unfold search at hs
      obtain ⟨w, hw⟩ := of_decide_eq_true hs
      exact ⟨_, hw⟩
    · rintro ⟨x, hx⟩
      have hr := hB _ (real_of_int A b x hx)
      have hxB : ∀ i, -(B : ℤ) ≤ x i ∧ x i ≤ B := by
        intro i
        have := hr i
        rw [abs_le] at this
        constructor <;> [exact_mod_cast this.1; exact_mod_cast this.2]
      unfold search
      apply decide_eq_true
      refine ⟨fun i => ⟨(x i + B).toNat, by have := hxB i; omega⟩, ?_⟩
      have : latticePoint B (fun i => ⟨(x i + B).toNat, by have := hxB i; omega⟩) = x := by
        funext i
        simp only [latticePoint]
        have := hxB i
        omega
      rw [this]
      exact hx
  · obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℝ)).1 hb
    refine ⟨⌈R⌉₊, fun x hx i => ?_⟩
    have h1 := hR hx
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 : |x i| ≤ ‖x‖ := by
      rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x i
    have h3 := Nat.le_ceil R
    linarith
  · intro x hx i
    set A' := A.map (Int.cast : ℤ → ℝ)
    have e1 : x = U *ᵥ (A' *ᵥ x) := by
      rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
    have e2 : -x = V *ᵥ (A' *ᵥ x) := by
      rw [Matrix.mulVec_mulVec, hV, Matrix.neg_mulVec, Matrix.one_mulVec]
    have u1 := mulVec_mono U (fun i j => (hUV i j).1) (A' *ᵥ x) (fun j => (b j : ℝ)) hx i
    have v1 := mulVec_mono V (fun i j => (hUV i j).2) (A' *ᵥ x) (fun j => (b j : ℝ)) hx i
    have a1 : x i ≤ B := by
      have := congrFun e1 i
      rw [this]; exact le_trans u1 (hb i).1
    have a2 : -x i ≤ B := by
      have := congrFun e2 i
      rw [Pi.neg_apply] at this
      rw [this]; exact le_trans v1 (hb i).2
    rw [abs_le]
    constructor <;> linarith
