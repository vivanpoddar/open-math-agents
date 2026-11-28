import OMAStatements.S_oeis_a187252
import Mathlib

open OMA.S_oeis_a187252 PowerSeries

namespace OMA.P

/-- First-order inhomogeneous recurrence: a(k) = k a(k-1) - 2^(k-2) + (k-1)! for k >= 2. -/
lemma hd (G : ℚ⟦X⟧)
    (hG : (4 : ℚ) • (G * (1 - X))
      = -((2 : ℚ) • X - 1 + rescale (2 : ℚ) (exp ℚ) + (4 : ℚ) • logOneSub)) (j : ℕ) :
    a G (j + 2) - ((j : ℚ) + 2) * a G (j + 1) + 2 ^ j - ((j + 1).factorial : ℚ) = 0 := by
  have h := congrArg (coeff (j + 2)) hG
  have h1 : j + 2 ≠ 1 := by omega
  have h0 : j + 2 ≠ 0 := by omega
  have he : coeff (j + 2) (exp ℚ) = 1 / ((j + 2).factorial : ℚ) := by simp [coeff_exp]
  have hL : coeff (j + 2) ((4 : ℚ) • (G * (1 - X)))
      = 4 * (coeff (j + 2) G - coeff (j + 1) G) := by
    rw [show G * (1 - X) = G - X * G by ring, coeff_smul, map_sub, coeff_succ_X_mul]
    simp only [smul_eq_mul]
  have hR : coeff (j + 2) (-((2 : ℚ) • X - 1 + rescale (2 : ℚ) (exp ℚ) + (4 : ℚ) • logOneSub))
      = -(2 ^ (j + 2) / ((j + 2).factorial : ℚ) - 4 / ((j : ℚ) + 2)) := by
    unfold logOneSub
    simp only [map_neg, map_add, map_sub, coeff_smul, coeff_rescale, he, coeff_mk, coeff_X,
      coeff_one, if_neg h1, if_neg h0]
    push_cast
    ring
  rw [hL, hR] at h
  have hF : ((j + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (j + 1)
  have hj : ((j : ℚ) + 2) ≠ 0 := by positivity
  rw [Nat.factorial_succ (j + 1)] at h
  push_cast at h
  have h' : 4 * (coeff (j + 2) G - coeff (j + 1) G) * (((j : ℚ) + 2) * ((j + 1).factorial : ℚ))
      = -(2 ^ (j + 2) - 4 * ((j + 1).factorial : ℚ)) := by
    rw [h]
    field_simp
    ring
  unfold a
  rw [Nat.factorial_succ (j + 1)]
  push_cast
  linear_combination (1 / 4 : ℚ) * h'

end OMA.P

open OMA.P in
theorem OMA.solution : type_of% @OMA.S_oeis_a187252.main := by
  intro G hG n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 5 := ⟨n - 5, by omega⟩
  have t1 : N + 5 - 1 = N + 4 := by omega
  have t2 : N + 5 - 2 = N + 3 := by omega
  have t3 : N + 5 - 3 = N + 2 := by omega
  have t4 : N + 5 - 4 = N + 1 := by omega
  simp only [t1, t2, t3, t4]
  have h5 := hd G hG (N + 3)
  have h4 := hd G hG (N + 2)
  have h3 := hd G hG (N + 1)
  have h2 := hd G hG N
  simp only [Nat.factorial_succ] at h5 h4 h3 h2
  push_cast at h5 h4 h3 h2 ⊢
  linear_combination h5 + (-(N : ℚ) - 8) * h4 + 4 * ((N : ℚ) + 4) * h3 - 4 * ((N : ℚ) + 2) * h2
