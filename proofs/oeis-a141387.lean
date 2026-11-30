import OMAStatements.S_oeis_a141387
import Mathlib

namespace OMA141387Aux

open OMA.S_oeis_a141387 Finset

noncomputable def e (n r c : ℕ) : ℂ :=
  if r = c + 1 then ((Real.sqrt (((n - c) * (c + 1) : ℕ) : ℝ)) : ℂ) else 0

theorem raising_apply (n : ℕ) (r c : Fin (n + 1)) : raising n r c = e n r c := rfl

theorem cross (n a b : ℕ) : e n a b * e n b a = 0 := by
  unfold e
  split_ifs with h1 h2 <;> first | omega | simp

theorem e_sq (n a b : ℕ) : e n a b ^ 2 = if a = b + 1 then (((n - b) * (b + 1) : ℕ) : ℂ) else 0 := by
  unfold e
  split_ifs with h
  · rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  · simp

theorem sum_shift (n k : ℕ) (hk : k < n + 1) (f : ℕ → ℂ) :
    ∑ j ∈ range (n + 1), (if k = j + 1 then f j else 0) = if 0 < k then f (k - 1) else 0 := by
  rcases k with _ | k
  · simp
  · simp only [Nat.add_right_cancel_iff, Nat.succ_pos, if_true, Nat.add_sub_cancel]
    rw [Finset.sum_ite_eq]
    rw [if_pos (Finset.mem_range.2 (by omega))]

theorem sum_main (n k : ℕ) (hk : k < n + 1) :
    ∑ j ∈ range (n + 1), (1 / 4 : ℂ) * (e n k j ^ 2 + e n j k ^ 2) =
      ((n + 2 * k * (n - k) : ℕ) : ℂ) / 4 := by
  simp only [e_sq]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_shift n k hk, Finset.sum_ite_eq']
  have hnat : ((if 0 < k then (((n - (k - 1)) * (k - 1 + 1) : ℕ) : ℂ) else 0) +
      if k + 1 ∈ range (n + 1) then (((n - k) * (k + 1) : ℕ) : ℂ) else 0) =
      ((n + 2 * k * (n - k) : ℕ) : ℂ) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
    rcases k with _ | k
    · simp only [lt_irrefl, if_false, zero_add, Finset.mem_range]
      split_ifs <;> push_cast <;> ring_nf <;> simp_all <;> omega
    · have e1 : k + 1 + m - (k + 1 - 1) = m + 1 := by omega
      have e2 : k + 1 + m - (k + 1) = m := by omega
      rw [if_pos (by omega), e1, e2, Nat.add_sub_cancel]
      split_ifs with h
      · push_cast; ring
      · have : m = 0 := by rw [Finset.mem_range] at h; omega
        subst this; push_cast; ring
  rw [hnat]; ring

end OMA141387Aux

open OMA.S_oeis_a141387 OMA141387Aux Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a141387.main := by
  intro n k
  have hk : (k : ℕ) < n + 1 := k.2
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_apply]
    have h := sum_main n k hk
    rw [← Fin.sum_univ_eq_sum_range] at h
    unfold triangle
    rw [← h]
    apply Finset.sum_congr rfl
    intro j _
    simp only [J₁, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, raising_apply,
      smul_eq_mul]
    linear_combination (1 / 2 : ℂ) * cross n k j
  · rw [Matrix.mul_apply]
    have h := sum_main n k hk
    rw [← Fin.sum_univ_eq_sum_range] at h
    unfold triangle
    rw [← h]
    apply Finset.sum_congr rfl
    intro j _
    simp only [J₂, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, raising_apply,
      smul_eq_mul]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (-(1 / 4 : ℂ)) * (e n k j - e n j k) ^ 2 * hI + (-(1 / 2 : ℂ)) * cross n k j
