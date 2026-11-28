import OMAStatements.S_oeis_a119574
import Mathlib

open OMA.S_oeis_a119574 PowerSeries

namespace OMA.P

/-- The Catalan generating function over the rationals. -/
noncomputable def Cs : PowerSeries ℚ := PowerSeries.map (Nat.castRingHom ℚ) catalanSeries

lemma Cs_coeff (n : ℕ) : coeff n Cs = (catalan n : ℚ) := by
  unfold Cs
  rw [coeff_map, catalanSeries_coeff]
  rfl

lemma Cs0 : constantCoeff Cs = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, Cs_coeff]
  simp

lemma Cs_eq : Cs = 1 + X * Cs ^ 2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_one, map_mul, map_pow, map_X] at h
  unfold Cs
  linear_combination (-1 : ℚ⟦X⟧) * h

lemma cat_rel (m : ℕ) :
    ((m : ℚ) + 2) * (catalan (m + 1) : ℚ) = 2 * (2 * (m : ℚ) + 1) * (catalan m : ℚ) := by
  have h1 : ((m : ℚ) + 1 + 1) * (catalan (m + 1) : ℚ) = ((m + 1).centralBinom : ℚ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom (m + 1)
  have h2 : ((m : ℚ) + 1) * (catalan m : ℚ) = (m.centralBinom : ℚ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom m
  have h3 : ((m : ℚ) + 1) * ((m + 1).centralBinom : ℚ) = 2 * (2 * (m : ℚ) + 1) * (m.centralBinom : ℚ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ m
  have hm : ((m : ℚ) + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ hm
  linear_combination ((m : ℚ) + 1) * h1 + h3 - 2 * (2 * (m : ℚ) + 1) * h2

lemma a_eq (k : ℕ) : a k = ((k : ℚ) + 2) ^ 2 * (catalan k : ℚ) := by
  unfold a
  have h : ((k : ℚ) + 1) * (catalan k : ℚ) = ((2 * k).choose k : ℚ) := by
    have := succ_mul_catalan_eq_centralBinom k
    rw [Nat.centralBinom_eq_two_mul_choose] at this
    exact_mod_cast this
  have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
  rw [← h]
  field_simp

lemma main_id : (1 - 4 * X : ℚ⟦X⟧) ^ 2 * PowerSeries.mk a + (-1 + 14 * X - 36 * X ^ 2) * Cs
    = 3 - 10 * X := by
  have hL : (1 - 4 * X : ℚ⟦X⟧) ^ 2 * PowerSeries.mk a + (-1 + 14 * X - 36 * X ^ 2) * Cs
      = PowerSeries.mk a - C (8 : ℚ) * (X * PowerSeries.mk a) + C (16 : ℚ) * (X ^ 2 * PowerSeries.mk a)
        - Cs + C (14 : ℚ) * (X * Cs) - C (36 : ℚ) * (X ^ 2 * Cs) := by
    simp only [map_ofNat]
    ring
  have hR : (3 - 10 * X : ℚ⟦X⟧) = C (3 : ℚ) - C (10 : ℚ) * X := by simp only [map_ofNat]
  have x1 : ∀ (φ : ℚ⟦X⟧) (k : ℕ), coeff (k + 1) (X * φ) = coeff k φ := fun φ k =>
    coeff_succ_X_mul k φ
  have x2 : ∀ (φ : ℚ⟦X⟧) (k : ℕ), coeff (k + 2) (X ^ 2 * φ) = coeff k φ := fun φ k =>
    coeff_X_pow_mul φ 2 k
  rw [hL, hR]
  ext n
  rcases n with _ | _ | n
  · simp [Cs0, a_eq, coeff_X_pow_mul']
    norm_num
  · have y1 := x1 (PowerSeries.mk a) 0
    have y2 := x1 Cs 0
    simp only [zero_add] at y1 y2
    simp only [map_add, map_sub, coeff_C_mul, coeff_mk, Cs_coeff, y1, y2, coeff_X_pow_mul',
      coeff_C, coeff_one_X, a_eq]
    norm_num
  · have y1 : coeff (n + 2) (X * PowerSeries.mk a) = coeff (n + 1) (PowerSeries.mk a) :=
      x1 (PowerSeries.mk a) (n + 1)
    have y2 : coeff (n + 2) (X * Cs) = coeff (n + 1) Cs := x1 Cs (n + 1)
    have z0 : coeff (n + 2) (C (3 : ℚ)) = 0 := by rw [coeff_C, if_neg (by omega)]
    have z1 : coeff (n + 2) (X : ℚ⟦X⟧) = 0 := by rw [coeff_X, if_neg (by omega)]
    simp only [map_add, map_sub, coeff_C_mul, coeff_mk, Cs_coeff, y1, y2, x2, z0, z1, a_eq]
    have r1 := cat_rel n
    have r2 := cat_rel (n + 1)
    push_cast at r1 r2 ⊢
    linear_combination ((n : ℚ) + 5) * r2 - 2 * (2 * (n : ℚ) + 7) * r1

end OMA.P

open OMA.P in
theorem OMA.solution : type_of% @OMA.S_oeis_a119574.main := by
  have hS2 : (1 - 2 * X * Cs) ^ 2 = 1 - 4 * X := by linear_combination (-4 * X) * Cs_eq
  have hSne : (1 - 2 * X * Cs : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have h' := congrArg constantCoeff h
    simp at h'
  refine ⟨1 - 2 * X * Cs, ?_, hS2, ?_⟩
  · simp
  · have key : (1 - 2 * X * Cs) * (2 * X * (1 - 2 * X * Cs) ^ 3 * PowerSeries.mk a
        - (-1 + 14 * X - 36 * X ^ 2 + (1 - 2 * X * Cs) ^ 3)) = 0 := by
      linear_combination ((2 * X * PowerSeries.mk a - 1) * ((1 - 2 * X * Cs) ^ 2 + (1 - 4 * X))) * hS2
        + (2 * X) * main_id
    exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hSne)
