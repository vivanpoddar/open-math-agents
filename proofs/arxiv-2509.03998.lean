import OMAStatements.S_arxiv_2509_03998
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_03998.main := by
  intro x y
  constructor
  · intro h
    by_cases hx : x = 0
    · subst hx
      refine ⟨rfl, ?_⟩
      have : y ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    · exfalso
      have h4 : (2 * y) ^ 2 = x ^ 2 * (2 * (2 * x + 1)) := by linear_combination 2 * h
      have hd : x ^ 2 ∣ (2 * y) ^ 2 := ⟨_, h4⟩
      obtain ⟨c, hc⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp hd
      rw [hc] at h4
      have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
      have hc2 : c ^ 2 = 2 * (2 * x + 1) := by
        apply mul_left_cancel₀ hx2
        linear_combination h4
      obtain ⟨d, rfl | rfl⟩ := Int.even_or_odd' c
      · have : 4 * d ^ 2 = 4 * x + 2 := by linear_combination hc2
        generalize d ^ 2 = D at this
        omega
      · have : 4 * d ^ 2 + 4 * d + 1 = 4 * x + 2 := by linear_combination hc2
        generalize d ^ 2 = D at this
        omega
  · rintro ⟨rfl, rfl⟩
    ring
