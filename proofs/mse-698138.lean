import OMAStatements.S_mse_698138
import Mathlib

open OMA.S_mse_698138 in
theorem OMA.solution : type_of% @OMA.S_mse_698138.main := by
  intro k hk
  have nprime : ∀ u v : ℤ, 2 ≤ u → 2 ≤ v → ¬ Prime (u * v) := by
    intro u v hu hv hp
    rcases hp.irreducible.isUnit_or_isUnit rfl with h | h <;>
      rcases Int.isUnit_iff.mp h with h | h <;> omega
  have factor : ∀ N : ℤ, 2 ≤ N → ¬ Prime N → ∃ u v : ℤ, 2 ≤ u ∧ 2 ≤ v ∧ N = u * v := by
    intro N hN hnp
    rw [Int.prime_iff_natAbs_prime] at hnp
    obtain ⟨d, hd, hd2, hdlt⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hnp
    obtain ⟨e, he⟩ := hd
    have he2 : 1 < e := by
      have : d * 1 < d * e := by rw [mul_one, ← he]; exact hdlt
      exact Nat.lt_of_mul_lt_mul_left this
    refine ⟨d, e, by exact_mod_cast hd2, by exact_mod_cast he2, ?_⟩
    have : (N.natAbs : ℤ) = N := Int.natAbs_of_nonneg (by omega)
    rw [← this, he]; push_cast; ring
  have l6 := fun u : ℤ => Int.emod_nonneg u (by norm_num : (6 : ℤ) ≠ 0)
  have r6 := fun u : ℤ => Int.emod_lt_of_pos u (by norm_num : (0 : ℤ) < 6)
  constructor
  · rintro ⟨h1, h2⟩ ⟨a, b, ha, hb, h | h | h | h⟩
    · apply nprime (6 * a + 1) (6 * b + 1) (by omega) (by omega)
      rw [show (6 * a + 1) * (6 * b + 1) = 6 * k + 1 by rw [h]; ring]; exact h2
    · apply nprime (6 * a - 1) (6 * b - 1) (by omega) (by omega)
      rw [show (6 * a - 1) * (6 * b - 1) = 6 * k + 1 by rw [h]; ring]; exact h2
    · apply nprime (6 * a - 1) (6 * b + 1) (by omega) (by omega)
      rw [show (6 * a - 1) * (6 * b + 1) = 6 * k - 1 by rw [h]; ring]; exact h1
    · apply nprime (6 * a + 1) (6 * b - 1) (by omega) (by omega)
      rw [show (6 * a + 1) * (6 * b - 1) = 6 * k - 1 by rw [h]; ring]; exact h1
  · intro hex
    constructor
    · by_contra hnp
      obtain ⟨u, v, hu, hv, huv⟩ := factor (6 * k - 1) (by omega) hnp
      have hm : (u % 6) * (v % 6) % 6 = 5 := by rw [← Int.mul_emod, ← huv]; omega
      have key : (u % 6 = 1 ∧ v % 6 = 5) ∨ (u % 6 = 5 ∧ v % 6 = 1) := by
        have a1 := l6 u; have a2 := r6 u; have a3 := l6 v; have a4 := r6 v
        generalize u % 6 = r at *
        generalize v % 6 = t at *
        interval_cases r <;> interval_cases t <;> omega
      rcases key with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · apply hex
        refine ⟨u / 6, v / 6 + 1, by omega, by omega, Or.inr (Or.inr (Or.inr ?_))⟩
        have hu' : u = 6 * (u / 6) + 1 := by omega
        have hv' : v = 6 * (v / 6 + 1) - 1 := by omega
        have : 6 * k = 6 * (6 * (u / 6) * (v / 6 + 1) - u / 6 + (v / 6 + 1)) := by
          linear_combination huv + v * hu' + (6 * (u / 6) + 1) * hv'
        exact Int.eq_of_mul_eq_mul_left (by norm_num) this
      · apply hex
        refine ⟨v / 6, u / 6 + 1, by omega, by omega, Or.inr (Or.inr (Or.inr ?_))⟩
        have hv' : v = 6 * (v / 6) + 1 := by omega
        have hu' : u = 6 * (u / 6 + 1) - 1 := by omega
        have : 6 * k = 6 * (6 * (v / 6) * (u / 6 + 1) - v / 6 + (u / 6 + 1)) := by
          linear_combination huv + u * hv' + (6 * (v / 6) + 1) * hu'
        exact Int.eq_of_mul_eq_mul_left (by norm_num) this
    · by_contra hnp
      obtain ⟨u, v, hu, hv, huv⟩ := factor (6 * k + 1) (by omega) hnp
      have hm : (u % 6) * (v % 6) % 6 = 1 := by rw [← Int.mul_emod, ← huv]; omega
      have key : (u % 6 = 1 ∧ v % 6 = 1) ∨ (u % 6 = 5 ∧ v % 6 = 5) := by
        have a1 := l6 u; have a2 := r6 u; have a3 := l6 v; have a4 := r6 v
        generalize u % 6 = r at *
        generalize v % 6 = t at *
        interval_cases r <;> interval_cases t <;> omega
      rcases key with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · apply hex
        refine ⟨u / 6, v / 6, by omega, by omega, Or.inl ?_⟩
        have hu' : u = 6 * (u / 6) + 1 := by omega
        have hv' : v = 6 * (v / 6) + 1 := by omega
        have : 6 * k = 6 * (6 * (u / 6) * (v / 6) + u / 6 + v / 6) := by
          linear_combination huv + v * hu' + (6 * (u / 6) + 1) * hv'
        exact Int.eq_of_mul_eq_mul_left (by norm_num) this
      · apply hex
        refine ⟨u / 6 + 1, v / 6 + 1, by omega, by omega, Or.inr (Or.inl ?_)⟩
        have hu' : u = 6 * (u / 6 + 1) - 1 := by omega
        have hv' : v = 6 * (v / 6 + 1) - 1 := by omega
        have : 6 * k = 6 * (6 * (u / 6 + 1) * (v / 6 + 1) - (u / 6 + 1) - (v / 6 + 1)) := by
          linear_combination huv + v * hu' + (6 * (u / 6 + 1) - 1) * hv'
        exact Int.eq_of_mul_eq_mul_left (by norm_num) this
