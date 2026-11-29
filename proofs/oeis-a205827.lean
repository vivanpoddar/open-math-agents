import OMAStatements.S_oeis_a205827
import Mathlib

open OMA.S_oeis_a205827

theorem OMA.solution : type_of% @OMA.S_oeis_a205827.main := by
  have hpos : ∀ k : ℕ, 0 < p k := fun k => by
    unfold p
    exact_mod_cast (Nat.prime_nth_prime (k - 1)).pos
  have key : ∀ k : ℕ, 1 ≤ k → ((p (k + 1) / p k) ^ k < p k ↔
      p (k + 1) ^ (1 / ((k : ℝ) + 1)) < p k ^ (1 / (k : ℝ))) := by
    intro k hk
    have ha := hpos k
    have hb := hpos (k + 1)
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have e1 : (p (k + 1) / p k) ^ k < p k ↔ p (k + 1) ^ k < p k ^ (k + 1) := by
      rw [div_pow, div_lt_iff₀ (pow_pos ha k), ← pow_succ']
    have e2 : p (k + 1) ^ (1 / ((k : ℝ) + 1)) < p k ^ (1 / (k : ℝ)) ↔
        p (k + 1) ^ k < p k ^ (k + 1) := by
      have hz : (0 : ℝ) < (k : ℝ) * ((k : ℝ) + 1) := by positivity
      rw [← Real.rpow_lt_rpow_iff (Real.rpow_nonneg hb.le _) (Real.rpow_nonneg ha.le _) hz,
        ← Real.rpow_mul hb.le, ← Real.rpow_mul ha.le]
      have x1 : 1 / ((k : ℝ) + 1) * ((k : ℝ) * ((k : ℝ) + 1)) = ((k : ℕ) : ℝ) := by
        field_simp
      have x2 : 1 / (k : ℝ) * ((k : ℝ) * ((k : ℝ) + 1)) = ((k + 1 : ℕ) : ℝ) := by
        push_cast
        field_simp
      rw [x1, x2, Real.rpow_natCast, Real.rpow_natCast]
    rw [e1, e2]
  exact ⟨fun h k hk => (key k hk).1 (h k hk), fun h k hk => (key k hk).2 (h k hk)⟩
