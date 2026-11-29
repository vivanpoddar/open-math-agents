import OMAStatements.S_oeis_a238549
import Mathlib

open OMA.S_oeis_a238549 PowerSeries

namespace OMA.P

lemma t_even (j : ℕ) : t (2 * j) = 2 ^ j := by
  unfold t
  have e1 : ((-1 : ℤ)) ^ (2 * j) = 1 := by rw [pow_mul]; norm_num
  have e2 : (2 * ((2 * j : ℕ) : ℤ) - 1 + 1) / 4 = (j : ℤ) := by push_cast; omega
  rw [e1, e2, Int.toNat_natCast]
  norm_num

lemma t_odd (j : ℕ) : t (2 * j + 1) = 4 * 2 ^ j := by
  unfold t
  have e1 : ((-1 : ℤ)) ^ (2 * j + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  have e2 : (2 * ((2 * j + 1 : ℕ) : ℤ) - 1 + -1) / 4 = (j : ℤ) := by push_cast; omega
  rw [e1, e2, Int.toNat_natCast]
  have e3 : ((5 : ℤ) - 3 * -1) * 2 ^ j = 2 * (4 * 2 ^ j) := by ring
  rw [e3, Int.mul_ediv_cancel_left _ (by norm_num)]

lemma t_step (m : ℕ) : t (m + 2) = 2 * t m := by
  rcases Nat.even_or_odd' m with ⟨j, h | h⟩
  · subst h
    rw [show 2 * j + 2 = 2 * (j + 1) from by ring, t_even, t_even]
    ring
  · subst h
    rw [show 2 * j + 1 + 2 = 2 * (j + 1) + 1 from by ring, t_odd, t_odd]
    ring

lemma a_succ (n : ℕ) : a (n + 1) = 1 + ∑ i ∈ Finset.range n, t i := by
  unfold a
  rcases n with _ | n
  · simp
  · rw [if_neg (by omega)]
    rfl

lemma a_step (n : ℕ) : a (n + 2) = a (n + 1) + t n := by
  rw [a_succ (n + 1), a_succ n, Finset.sum_range_succ]
  ring

lemma a_rec (m : ℕ) : a (m + 4) = a (m + 3) + 2 * a (m + 2) - 2 * a (m + 1) := by
  have h1 := a_step (m + 2)
  have h2 := a_step m
  have h3 := t_step m
  rw [show m + 2 + 2 = m + 4 from rfl, show m + 2 + 1 = m + 3 from rfl] at h1
  linarith

lemma a1 : a 1 = 1 := by decide
lemma a2 : a 2 = 2 := by decide
lemma a3 : a 3 = 6 := by decide

/-- the coefficient sequence of the generating function -/
def u (n : ℕ) : ℚ := if n = 0 then 0 else (a n : ℚ)

lemma u_pos (n : ℕ) : u (n + 1) = (a (n + 1) : ℚ) := by
  unfold u
  rw [if_neg (by omega)]

lemma H1 (v : ℕ → ℚ) (d m : ℕ) (h : m < d) : coeff m (X ^ d * mk v) = 0 := by
  rw [coeff_X_pow_mul', if_neg (by omega)]

lemma H3 (v : ℕ → ℚ) (d m k : ℕ) (h : m = k + d) : coeff m (X ^ d * mk v) = v k := by
  subst h
  rw [coeff_X_pow_mul, coeff_mk]

lemma c2 : (C (2 : ℚ) : ℚ⟦X⟧) = 2 := map_ofNat C 2

lemma gf : mk u * ((X - 1) * (2 * X ^ 2 - 1)) = X * (2 * X ^ 2 + X + 1) := by
  have e : mk u * ((X - 1) * (2 * X ^ 2 - 1))
      = mk u - X ^ 1 * mk u - C 2 * (X ^ 2 * mk u) + C 2 * (X ^ 3 * mk u) := by
    rw [c2]
    ring
  have e' : (X * (2 * X ^ 2 + X + 1) : ℚ⟦X⟧) = C 2 * X ^ 3 + X ^ 2 + X ^ 1 := by
    rw [c2]
    ring
  rw [e, e']
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mk, coeff_X_pow]
  have u0 : u 0 = 0 := rfl
  have u1 : u 1 = 1 := by rw [u_pos 0, a1]; norm_num
  have u2 : u 2 = 2 := by rw [u_pos 1, a2]; norm_num
  have u3 : u 3 = 6 := by rw [u_pos 2, a3]; norm_num
  rcases Nat.lt_or_ge n 4 with h | h
  · interval_cases n
    · rw [H1 _ 1 0 (by norm_num), H1 _ 2 0 (by norm_num), H1 _ 3 0 (by norm_num), u0]
      norm_num
    · rw [H3 _ 1 1 0 rfl, H1 _ 2 1 (by norm_num), H1 _ 3 1 (by norm_num), u0, u1]
      norm_num
    · rw [H3 _ 1 2 1 rfl, H3 _ 2 2 0 rfl, H1 _ 3 2 (by norm_num), u0, u1, u2]
      norm_num
    · rw [H3 _ 1 3 2 rfl, H3 _ 2 3 1 rfl, H3 _ 3 3 0 rfl, u0, u1, u2, u3]
      norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    rw [H3 _ 1 (m + 4) (m + 3) rfl, H3 _ 2 (m + 4) (m + 2) rfl, H3 _ 3 (m + 4) (m + 1) rfl,
      if_neg (by omega), if_neg (by omega), if_neg (by omega),
      u_pos (m + 3), u_pos (m + 2), u_pos (m + 1), u_pos m, a_rec m]
    push_cast
    ring

end OMA.P

theorem OMA.solution : type_of% @OMA.S_oeis_a238549.main := by
  refine ⟨?_, OMA.P.gf⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  exact OMA.P.a_rec m
