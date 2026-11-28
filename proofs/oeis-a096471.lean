import OMAStatements.S_oeis_a096471
import Mathlib

open OMA.S_oeis_a096471 PowerSeries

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

lemma theta2 (G : PowerSeries ℚ) : X * derivative ℚ (X * derivative ℚ G)
    = X * derivative ℚ G + X ^ 2 * derivative ℚ (derivative ℚ G) := by
  rw [Derivation.leibniz, derivative_X]
  simp only [smul_eq_mul]
  ring

lemma half (a : PowerSeries ℚ) (h : 2 * a = 0) : a = 0 := by
  have h2 : (2 : PowerSeries ℚ) ≠ 0 := by
    intro h
    have h' := congrArg constantCoeff h
    simp only [map_ofNat, map_zero] at h'
    norm_num at h'
  exact (mul_eq_zero.mp h).resolve_left h2

lemma S_ne (S : ℚ⟦X⟧) (hS : S ^ 2 * (1 - X) = 1 + X) : S ≠ 0 := by
  intro h
  rw [h] at hS
  have h' := congrArg constantCoeff hS
  simp at h'

lemma oneSub_ne : (1 - X : ℚ⟦X⟧) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  simp at h'

/-- (1 - X^2) S' = S -/
lemma hS1 (S : ℚ⟦X⟧) (hS : S ^ 2 * (1 - X) = 1 + X) : (1 - X ^ 2) * derivative ℚ S = S := by
  have h := congrArg (derivative ℚ) hS
  simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub,
    pow_one] at h
  have h2 : (2 : ℚ⟦X⟧) * ((S * (1 - X)) * ((1 - X ^ 2) * derivative ℚ S - S)) = 0 := by
    linear_combination (1 - X ^ 2) * h - (1 - X) * hS
  have h3 := half _ h2
  have h4 := (mul_eq_zero.mp h3).resolve_left (mul_ne_zero (S_ne S hS) oneSub_ne)
  exact sub_eq_zero.mp h4

/-- (1 - X^2) G' - G = X S -/
lemma hA (S L G : ℚ⟦X⟧) (hS : S ^ 2 * (1 - X) = 1 + X)
    (hL : (1 - X ^ 2) * derivative ℚ L = -(2 * X)) (hG : 2 * G = -(S * L)) :
    (1 - X ^ 2) * derivative ℚ G - G = X * S := by
  have dG := congrArg (derivative ℚ) hG
  simp only [map_neg, Derivation.leibniz, smul_eq_mul, dOfNat] at dG
  have h2 : (2 : ℚ⟦X⟧) * ((1 - X ^ 2) * derivative ℚ G - G - X * S) = 0 := by
    linear_combination (1 - X ^ 2) * dG - L * hS1 S hS - S * hL - hG
  have := half _ h2
  linear_combination this

lemma ode (S L G : ℚ⟦X⟧) (hS : S ^ 2 * (1 - X) = 1 + X)
    (hL : (1 - X ^ 2) * derivative ℚ L = -(2 * X)) (hG : 2 * G = -(S * L)) :
    X * (1 - X ^ 2) * ((1 - X ^ 2) * derivative ℚ (derivative ℚ G) - (2 * X + 1) * derivative ℚ G)
      - (1 + X - X ^ 2) * ((1 - X ^ 2) * derivative ℚ G - G) = 0 := by
  have hA' := congrArg (derivative ℚ) (hA S L G hS hL hG)
  simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, dOfNat, Derivation.map_one_eq_zero, Nat.reduceSub,
    pow_one] at hA'
  linear_combination (X * (1 - X ^ 2)) * hA' + X ^ 2 * hS1 S hS
    - (1 + X - X ^ 2) * hA S L G hS hL hG

lemma hTC (S L G : ℚ⟦X⟧) (hS : S ^ 2 * (1 - X) = 1 + X)
    (hL : (1 - X ^ 2) * derivative ℚ L = -(2 * X)) (hG : 2 * G = -(S * L)) :
    X * derivative ℚ (X * derivative ℚ G)
      - C (2 : ℚ) * (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G)))
      + X ^ 4 * (X * derivative ℚ (X * derivative ℚ G))
      - C (2 : ℚ) * (X * derivative ℚ G) - C (2 : ℚ) * (X ^ 1 * (X * derivative ℚ G))
      + C (2 : ℚ) * (X ^ 2 * (X * derivative ℚ G)) + C (2 : ℚ) * (X ^ 3 * (X * derivative ℚ G))
      + X ^ 1 * G + X ^ 2 * G - X ^ 3 * G = 0 := by
  simp only [map_ofNat]
  linear_combination X * ode S L G hS hL hG + (1 - 2 * X ^ 2 + X ^ 4) * theta2 G

lemma hrec (S L G : ℚ⟦X⟧) (hS : S ^ 2 * (1 - X) = 1 + X)
    (hL : (1 - X ^ 2) * derivative ℚ L = -(2 * X)) (hG : 2 * G = -(S * L)) (N : ℕ) :
    (((N : ℚ) + 4) ^ 2 - 2 * ((N : ℚ) + 4)) * coeff (N + 4) G
      - (2 * ((N : ℚ) + 4) - 3) * coeff (N + 3) G
      + (-2 * ((N : ℚ) + 2) ^ 2 + 2 * ((N : ℚ) + 2) + 1) * coeff (N + 2) G
      + (2 * ((N : ℚ) + 4) - 7) * coeff (N + 1) G + (N : ℚ) ^ 2 * coeff N G = 0 := by
  have h := congrArg (coeff (N + 4)) (hTC S L G hS hL hG)
  have t1 : coeff (N + 4) (X * derivative ℚ (X * derivative ℚ G))
      = ((N : ℚ) + 4) * (((N : ℚ) + 4) * coeff (N + 4) G) := by
    rw [coeff_theta, coeff_theta]
    push_cast
    ring
  have t2 : coeff (N + 4) (X ^ 2 * (X * derivative ℚ (X * derivative ℚ G)))
      = ((N : ℚ) + 2) * (((N : ℚ) + 2) * coeff (N + 2) G) := by
    rw [show N + 4 = N + 2 + 2 from rfl, coeff_X_pow_mul, coeff_theta, coeff_theta]
    push_cast
    ring
  have t3 : coeff (N + 4) (X ^ 4 * (X * derivative ℚ (X * derivative ℚ G)))
      = (N : ℚ) * ((N : ℚ) * coeff N G) := by
    rw [coeff_X_pow_mul, coeff_theta, coeff_theta]
  have t4 : coeff (N + 4) (X * derivative ℚ G) = ((N : ℚ) + 4) * coeff (N + 4) G := by
    rw [coeff_theta]
    push_cast
    ring
  have t5 : coeff (N + 4) (X ^ 1 * (X * derivative ℚ G)) = ((N : ℚ) + 3) * coeff (N + 3) G := by
    rw [show N + 4 = N + 3 + 1 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have t6 : coeff (N + 4) (X ^ 2 * (X * derivative ℚ G)) = ((N : ℚ) + 2) * coeff (N + 2) G := by
    rw [show N + 4 = N + 2 + 2 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have t7 : coeff (N + 4) (X ^ 3 * (X * derivative ℚ G)) = ((N : ℚ) + 1) * coeff (N + 1) G := by
    rw [show N + 4 = N + 1 + 3 from rfl, coeff_X_pow_mul, coeff_theta]
    push_cast
    ring
  have t8 : coeff (N + 4) (X ^ 1 * G) = coeff (N + 3) G := by
    rw [show N + 4 = N + 3 + 1 from rfl, coeff_X_pow_mul]
  have t9 : coeff (N + 4) (X ^ 2 * G) = coeff (N + 2) G := by
    rw [show N + 4 = N + 2 + 2 from rfl, coeff_X_pow_mul]
  have t10 : coeff (N + 4) (X ^ 3 * G) = coeff (N + 1) G := by
    rw [show N + 4 = N + 1 + 3 from rfl, coeff_X_pow_mul]
  simp only [map_add, map_sub, coeff_C_mul, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, map_zero] at h
  linear_combination h

end OMA.P

open OMA.P in
theorem OMA.solution : type_of% @OMA.S_oeis_a096471.main := by
  intro S L G hS _ _ hL hG n hn
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 5 := ⟨n - 5, by omega⟩
  have t1 : M + 5 - 1 = M + 4 := by omega
  have t2 : M + 5 - 2 = M + 3 := by omega
  have t3 : M + 5 - 3 = M + 2 := by omega
  have t4 : M + 5 - 4 = M + 1 := by omega
  have t5 : M + 5 - 5 = M := by omega
  simp only [t1, t2, t3, t4, t5]
  have r1 := hrec S L G hS hL hG (M + 1)
  have r0 := hrec S L G hS hL hG M
  unfold a
  simp only [Nat.factorial_succ]
  push_cast at r1 r0 ⊢
  linear_combination ((M.factorial : ℚ) * ((M : ℚ) + 1) * ((M : ℚ) + 2) * ((M : ℚ) + 4)) * r1
    - ((M.factorial : ℚ) * ((M : ℚ) + 1) * ((M : ℚ) + 2)) * r0
