import OMAStatements.S_oeis_a097192
import Mathlib

namespace OMA.P097192

open PowerSeries

lemma dOfNat (m : ℕ) [m.AtLeastTwo] : derivative ℚ (ofNat(m) : PowerSeries ℚ) = 0 := by
  rw [← Nat.cast_ofNat (R := PowerSeries ℚ)]
  exact Derivation.map_natCast _ _

/-- The derivative of the defining relation, factored. -/
lemma dfac (G : PowerSeries ℚ) : derivative ℚ (G ^ 9 * (1 - 27 * X) ^ 8)
    = G ^ 8 * (1 - 27 * X) ^ 7 * (9 * ((1 - 27 * X) * derivative ℚ G - 24 * G)) := by
  simp only [map_sub, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul, nsmul_eq_mul,
    Derivation.map_one_eq_zero, mul_zero, add_zero, dOfNat, Nat.cast_ofNat, Nat.reduceSub, mul_one, zero_sub]
  ring

/-- The first-order differential equation (1 - 27 x) G' = 24 G. -/
lemma ode (G : PowerSeries ℚ) (hG : G ^ 9 * (1 - 27 * X) ^ 8 = 1) :
    (1 - 27 * X) * derivative ℚ G = 24 * G := by
  have h := congrArg (derivative ℚ) hG
  rw [dfac, Derivation.map_one_eq_zero] at h
  have hG0 : G ≠ 0 := by
    rintro rfl
    simp at hG
  have hD0 : (1 - 27 * X : PowerSeries ℚ) ≠ 0 := by
    intro h0
    rw [h0] at hG
    simp at hG
  have h9 : (9 : PowerSeries ℚ) ≠ 0 := by
    intro h9
    rw [show (9 : PowerSeries ℚ) = C (9 : ℚ) from (map_ofNat C 9).symm] at h9
    have := congrArg (coeff 0) h9
    simp at this
  rcases mul_eq_zero.mp h with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h2) hG0
    · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h2) hD0
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 h9
    · linear_combination h2

lemma hrec (G : PowerSeries ℚ) (hG : G ^ 9 * (1 - 27 * X) ^ 8 = 1) (N : ℕ) :
    ((N : ℚ) + 1) * coeff (N + 1) G - (27 * (N : ℚ) + 24) * coeff N G = 0 := by
  have h := congrArg (coeff N) (ode G hG)
  have e1 : coeff N ((1 - 27 * X) * derivative ℚ G)
      = ((N : ℚ) + 1) * coeff (N + 1) G - 27 * ((N : ℚ) * coeff N G) := by
    have : (1 - 27 * X) * derivative ℚ G = derivative ℚ G - 27 * (X * derivative ℚ G) := by ring
    rw [this, map_sub, coeff_derivative]
    have e2 : coeff N (27 * (X * derivative ℚ G)) = 27 * ((N : ℚ) * coeff N G) := by
      have : (27 : PowerSeries ℚ) = C (27 : ℚ) := (map_ofNat C 27).symm
      rw [this, coeff_C_mul]
      congr 1
      rcases N with _ | k
      · simp
      · rw [coeff_succ_X_mul, coeff_derivative]
        push_cast
        ring
    rw [e2]
    ring
  have e3 : coeff N (24 * G) = 24 * coeff N G := by
    have : (24 : PowerSeries ℚ) = C (24 : ℚ) := (map_ofNat C 24).symm
    rw [this, coeff_C_mul]
  rw [e1, e3] at h
  linear_combination h

end OMA.P097192

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a097192.main := by
  intro G hG n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have h := OMA.P097192.hrec G hG N
  have t1 : N + 1 - 1 = N := by omega
  rw [t1]
  push_cast
  linear_combination h
