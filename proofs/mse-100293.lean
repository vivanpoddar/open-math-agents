import OMAStatements.S_mse_100293
import Mathlib

namespace OMA.P_mse_100293

theorem uniq (m : ℤ) (hm : 0 < m) (x a b : ℤ) (h1 : 0 ≤ x - m * a) (h2 : x - m * a < m)
    (h3 : 0 ≤ x - m * b) (h4 : x - m * b < m) : a = b := by
  have hab : a ≤ b := by
    by_contra h
    push_neg at h
    nlinarith [mul_le_mul_of_nonneg_left (show b + 1 ≤ a by omega) hm.le]
  have hba : b ≤ a := by
    by_contra h
    push_neg at h
    nlinarith [mul_le_mul_of_nonneg_left (show a + 1 ≤ b by omega) hm.le]
  omega

end OMA.P_mse_100293

open OMA.S_mse_100293 in
theorem OMA.solution : type_of% @OMA.S_mse_100293.main := by
  intro n hn
  refine ⟨?_, ?_⟩
  · intro x y
    unfold inRectangle inL
    omega
  · intro x y
    have h3 : (0 : ℤ) < 3 * n := by omega
    have h2 : (0 : ℤ) < 2 * n := by omega
    refine ⟨(x / (3 * n), y / (2 * n)), ?_, ?_⟩
    · show inRectangle n (x - 3 * n * (x / (3 * n))) (y - 2 * n * (y / (2 * n)))
      rw [← Int.emod_def, ← Int.emod_def]
      exact ⟨Int.emod_nonneg _ h3.ne', Int.emod_lt_of_pos _ h3, Int.emod_nonneg _ h2.ne',
        Int.emod_lt_of_pos _ h2⟩
    · rintro ⟨a, b⟩ ⟨ha1, ha2, hb1, hb2⟩
      simp only at ha1 ha2 hb1 hb2
      have ea := Int.emod_def x (3 * n)
      have eb := Int.emod_def y (2 * n)
      refine Prod.ext ?_ ?_
      · exact OMA.P_mse_100293.uniq (3 * n) h3 x a (x / (3 * n)) ha1 ha2
          (by rw [← ea]; exact Int.emod_nonneg _ h3.ne') (by rw [← ea]; exact Int.emod_lt_of_pos _ h3)
      · exact OMA.P_mse_100293.uniq (2 * n) h2 y b (y / (2 * n)) hb1 hb2
          (by rw [← eb]; exact Int.emod_nonneg _ h2.ne') (by rw [← eb]; exact Int.emod_lt_of_pos _ h2)
