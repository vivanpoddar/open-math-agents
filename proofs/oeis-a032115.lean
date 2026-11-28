import OMAStatements.S_oeis_a032115
import Mathlib

open OMA.S_oeis_a032115 PowerSeries

namespace OMA.P

lemma dOfNat (m : ℕ) [m.AtLeastTwo] : derivative ℚ (ofNat(m) : PowerSeries ℚ) = 0 := by
  rw [← Nat.cast_ofNat (R := PowerSeries ℚ)]
  exact Derivation.map_natCast _ _

lemma coeff_theta (F : PowerSeries ℚ) (k : ℕ) :
    coeff k (X * derivative ℚ F) = (k : ℚ) * coeff k F := by
  rcases k with _ | k
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

/-- V = 2 G - 2 + W with W = (1 - 2X) exp, so that V W = 1. -/
noncomputable def V (G : ℚ⟦X⟧) : ℚ⟦X⟧ := 2 * G - 2 + (1 - 2 * X) * exp ℚ

lemma VW (G : ℚ⟦X⟧) (hG : G * (2 * (1 - 2 * X) * PowerSeries.exp ℚ)
    = 1 + 2 * (1 - 2 * X) * PowerSeries.exp ℚ - (1 - 2 * X) ^ 2 * (PowerSeries.exp ℚ) ^ 2) :
    V G * ((1 - 2 * X) * exp ℚ) = 1 := by
  unfold V
  linear_combination hG

lemma exp_ne : (exp ℚ : ℚ⟦X⟧) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp at h'

lemma dV (G : ℚ⟦X⟧) (hG : G * (2 * (1 - 2 * X) * PowerSeries.exp ℚ)
    = 1 + 2 * (1 - 2 * X) * PowerSeries.exp ℚ - (1 - 2 * X) ^ 2 * (PowerSeries.exp ℚ) ^ 2) :
    (1 - 2 * X) * derivative ℚ (V G) = (1 + 2 * X) * V G := by
  have h := congrArg (derivative ℚ) (VW G hG)
  simp only [map_sub, Derivation.leibniz, derivative_exp, derivative_X, smul_eq_mul, dOfNat,
    Derivation.map_one_eq_zero] at h
  have hm : exp ℚ * ((1 - 2 * X) * derivative ℚ (V G) - (1 + 2 * X) * V G) = 0 := by
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left exp_ne)

lemma vrec (G : ℚ⟦X⟧) (hG : G * (2 * (1 - 2 * X) * PowerSeries.exp ℚ)
    = 1 + 2 * (1 - 2 * X) * PowerSeries.exp ℚ - (1 - 2 * X) ^ 2 * (PowerSeries.exp ℚ) ^ 2) (N : ℕ) :
    ((N : ℚ) + 2) * coeff (N + 2) (V G) - (2 * (N : ℚ) + 3) * coeff (N + 1) (V G)
      - 2 * coeff N (V G) = 0 := by
  have hTC : X * derivative ℚ (V G) - C (2 : ℚ) * (X ^ 1 * (X * derivative ℚ (V G)))
      - X ^ 1 * V G - C (2 : ℚ) * (X ^ 2 * V G) = 0 := by
    simp only [map_ofNat]
    linear_combination X * dV G hG
  have h := congrArg (coeff (N + 2)) hTC
  have e0 : coeff (N + 2) (X * derivative ℚ (V G)) = ((N : ℚ) + 2) * coeff (N + 2) (V G) := by
    rw [coeff_theta]
    push_cast
    ring
  have e1 : coeff (N + 2) (X ^ 1 * (X * derivative ℚ (V G)))
      = ((N : ℚ) + 1) * coeff (N + 1) (V G) := by
    rw [show N + 2 = N + 1 + 1 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have s1 : coeff (N + 2) (X ^ 1 * V G) = coeff (N + 1) (V G) := by
    rw [show N + 2 = N + 1 + 1 from rfl, coeff_X_pow_mul]
  have s2 : coeff (N + 2) (X ^ 2 * V G) = coeff N (V G) := by
    rw [coeff_X_pow_mul]
  simp only [map_add, map_sub, coeff_C_mul, e0, e1, s1, s2, map_zero] at h
  linear_combination h

noncomputable def al (G : ℚ⟦X⟧) (k : ℕ) : ℚ := (k.factorial : ℚ) * coeff k (V G)

lemma alrec (G : ℚ⟦X⟧) (hG : G * (2 * (1 - 2 * X) * PowerSeries.exp ℚ)
    = 1 + 2 * (1 - 2 * X) * PowerSeries.exp ℚ - (1 - 2 * X) ^ 2 * (PowerSeries.exp ℚ) ^ 2) (N : ℕ) :
    al G (N + 2) - (2 * (N : ℚ) + 3) * al G (N + 1) - 2 * ((N : ℚ) + 1) * al G N = 0 := by
  unfold al
  rw [Nat.factorial_succ (N + 1), Nat.factorial_succ N]
  push_cast
  linear_combination (((N : ℚ) + 1) * (N.factorial : ℚ)) * vrec G hG N

lemma a_eq (G : ℚ⟦X⟧) (j : ℕ) :
    a G (j + 1) = (al G (j + 1) - (1 - 2 * ((j : ℚ) + 1))) / 2 := by
  have he : ∀ k, coeff k (exp ℚ) = 1 / (k.factorial : ℚ) := fun k => by simp [coeff_exp]
  have hV : V G = C (2 : ℚ) * G - C (2 : ℚ) + exp ℚ - C (2 : ℚ) * (X * exp ℚ) := by
    unfold V
    simp only [map_ofNat]
    ring
  have hj : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hj1 : ((j : ℚ) + 1) ≠ 0 := by positivity
  unfold a al
  rw [hV]
  simp only [map_add, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_C, he, Nat.succ_ne_zero,
    if_false]
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring

end OMA.P

open OMA.P in
theorem OMA.solution : type_of% @OMA.S_oeis_a032115.main := by
  intro G hG n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 6 := ⟨n - 6, by omega⟩
  have t1 : N + 6 - 1 = N + 5 := by omega
  have t2 : N + 6 - 2 = N + 4 := by omega
  have t3 : N + 6 - 3 = N + 3 := by omega
  have t4 : N + 6 - 4 = N + 2 := by omega
  have t5 : N + 6 - 5 = N + 1 := by omega
  simp only [t1, t2, t3, t4, t5]
  rw [a_eq G (N + 5), a_eq G (N + 4), a_eq G (N + 3), a_eq G (N + 2), a_eq G (N + 1), a_eq G N]
  have r4 : al G (N + 6) - (2 * ((N : ℚ) + 4) + 3) * al G (N + 5)
      - 2 * (((N : ℚ) + 4) + 1) * al G (N + 4) = 0 := by
    have := alrec G hG (N + 4)
    push_cast at this
    exact this
  have r3 : al G (N + 5) - (2 * ((N : ℚ) + 3) + 3) * al G (N + 4)
      - 2 * (((N : ℚ) + 3) + 1) * al G (N + 3) = 0 := by
    have := alrec G hG (N + 3)
    push_cast at this
    exact this
  have r2 : al G (N + 4) - (2 * ((N : ℚ) + 2) + 3) * al G (N + 3)
      - 2 * (((N : ℚ) + 2) + 1) * al G (N + 2) = 0 := by
    have := alrec G hG (N + 2)
    push_cast at this
    exact this
  have r1 : al G (N + 3) - (2 * ((N : ℚ) + 1) + 3) * al G (N + 2)
      - 2 * (((N : ℚ) + 1) + 1) * al G (N + 1) = 0 := by
    have := alrec G hG (N + 1)
    push_cast at this
    exact this
  push_cast
  linear_combination (1 / 2 : ℚ) * r4 - (3 / 2 : ℚ) * r3 + (3 / 2 : ℚ) * r2 - (1 / 2 : ℚ) * r1
