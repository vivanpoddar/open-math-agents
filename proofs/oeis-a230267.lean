import OMAStatements.S_oeis_a230267
import Mathlib

open OMA.S_oeis_a230267 PowerSeries

namespace OMA.P

lemma H3 (v : ℕ → ℤ) (d m k : ℕ) (h : m = k + d) : coeff m (X ^ d * mk v) = v k := by
  subst h; rw [coeff_X_pow_mul, coeff_mk]

lemma c2 : (C (2 : ℤ) : ℤ⟦X⟧) = 2 := map_ofNat C 2

lemma d2_val (m : ℕ) : d2 m = if m % 6 = 0 then 1 else if m % 6 = 1 then 1 else
    if m % 6 = 2 then 1 else if m % 6 = 3 then -3 else if m % 6 = 4 then 5 else -3 := by
  have h3 : m % 3 = (m % 6) % 3 := by omega
  have h2 : m % 2 = (m % 6) % 2 := by omega
  have hlt : m % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have hz3 : (m : ℤ) % 3 = ((m % 6 % 3 : ℕ) : ℤ) := by omega
  have hz6 : (m : ℤ) % 6 = ((m % 6 : ℕ) : ℤ) := by omega
  unfold d2
  rw [hz3, hz6, h3, h2]
  generalize m % 6 = r at hlt
  interval_cases r <;> norm_num

lemma per (m : ℕ) : d2 (m + 7) + d2 (m + 6) = d2 (m + 4) + d2 (m + 3) := by
  rw [d2_val, d2_val, d2_val, d2_val]
  have h7 : (m + 7) % 6 = (m % 6 + 1) % 6 := by omega
  have h6 : (m + 6) % 6 = m % 6 := by omega
  have h4 : (m + 4) % 6 = (m % 6 + 4) % 6 := by omega
  have h3 : (m + 3) % 6 = (m % 6 + 3) % 6 := by omega
  have hlt : m % 6 < 6 := Nat.mod_lt _ (by norm_num)
  rw [h7, h6, h4, h3]
  generalize m % 6 = r at hlt
  interval_cases r <;> norm_num

end OMA.P

open OMA.P

theorem OMA.solution : type_of% @OMA.S_oeis_a230267.main := by
  have e : PowerSeries.mk (fun n => a n) * ((1 - X) * (1 - X ^ 2) * (1 - X ^ 3)) =
      mk (fun n => a n) - X ^ 1 * mk (fun n => a n) - X ^ 2 * mk (fun n => a n)
        + X ^ 4 * mk (fun n => a n) + X ^ 5 * mk (fun n => a n) - X ^ 6 * mk (fun n => a n) := by
    ring
  have e2 : (X * (X ^ 3 - 2 * X ^ 2 + 2 * X + 1) : ℤ⟦X⟧) =
      X ^ 4 - C (2 : ℤ) * X ^ 3 + C (2 : ℤ) * X ^ 2 + X ^ 1 := by
    rw [c2]; ring
  rw [e, e2]
  ext n
  rcases Nat.lt_or_ge n 7 with h | h
  · interval_cases n <;>
      simp only [map_add, map_sub, coeff_X_pow_mul', coeff_mk, coeff_X_pow, coeff_C_mul] <;> decide
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    have z : ∀ d, d < m + 7 → coeff (m + 7) (X ^ d : ℤ⟦X⟧) = 0 := fun d hd => by
      rw [coeff_X_pow, if_neg (by omega)]
    simp only [map_add, map_sub, coeff_C_mul]
    rw [z 4 (by omega), z 3 (by omega), z 2 (by omega), z 1 (by omega)]
    rw [coeff_mk, H3 _ 1 (m + 7) (m + 6) rfl,
      H3 _ 2 (m + 7) (m + 5) rfl, H3 _ 4 (m + 7) (m + 3) rfl, H3 _ 5 (m + 7) (m + 2) rfl,
      H3 _ 6 (m + 7) (m + 1) rfl]
    have r7 : a (m + 7) = a (m + 6) + d (m + 7) := rfl
    have r5 : a (m + 5) = a (m + 4) + d (m + 5) := rfl
    have r4 : a (m + 4) = a (m + 3) + d (m + 4) := rfl
    have r2 : a (m + 2) = a (m + 1) + d (m + 2) := rfl
    have s7 : d (m + 7) = d (m + 6) + d2 (m + 7) := rfl
    have s6 : d (m + 6) = d (m + 5) + d2 (m + 6) := rfl
    have s4 : d (m + 4) = d (m + 3) + d2 (m + 4) := rfl
    have s3 : d (m + 3) = d (m + 2) + d2 (m + 3) := rfl
    have hp := per m
    linarith
