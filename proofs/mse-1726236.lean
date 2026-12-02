import OMAStatements.S_mse_1726236
import Mathlib

namespace OMA.P_mse_1726236
open OMA.S_mse_1726236

theorem step (n : ℕ) : product (n + 1) =
    product n * (if (n + 1).Prime then (1 - 1 / ((n + 1 : ℕ) : ℚ))⁻¹ else 1) := by
  unfold product
  rw [Finset.prod_range_succ]

theorem factor_pos (p : ℕ) : 0 < (if p.Prime then (1 - 1 / (p : ℚ))⁻¹ else 1) := by
  split_ifs with h
  · have : (2 : ℚ) ≤ p := by exact_mod_cast h.two_le
    apply inv_pos.mpr
    have : 1 / (p : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
    linarith
  · norm_num

end OMA.P_mse_1726236

open OMA.S_mse_1726236 OMA.P_mse_1726236 in
theorem OMA.solution : type_of% @OMA.S_mse_1726236.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    unfold product
    exact Finset.prod_pos (fun p _ => factor_pos p)
  · intro p hp
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
    rw [step, if_pos hp, Nat.add_sub_cancel]
    have h2 : (2 : ℚ) ≤ ((q + 1 : ℕ) : ℚ) := by exact_mod_cast hp.two_le
    push_cast at h2 ⊢
    have hq : (0 : ℚ) < q := by linarith
    have hq0 : (q : ℚ) ≠ 0 := hq.ne'
    have e : (1 : ℚ) - 1 / ((q : ℚ) + 1) = q / (q + 1) := by field_simp; ring
    rw [e, inv_div, show (q : ℚ) + 1 - 1 = q by ring]
    rw [eq_div_iff hq0, sub_mul, mul_assoc, div_mul_cancel₀ _ hq0]
    ring
  · intro n hn hnp
    obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
    rw [step, if_neg hnp, mul_one, Nat.add_sub_cancel]
