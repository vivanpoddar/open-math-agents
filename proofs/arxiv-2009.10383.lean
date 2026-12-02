import OMAStatements.S_arxiv_2009_10383
import Mathlib

open OMA.S_arxiv_2009_10383 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2009_10383.main := by
  intro M L1 L2 m g h hM hL1 hL2 hL hm hg hh t y yn
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) M := ⟨le_refl _, hM⟩
  have h1L : 0 < 1 - L1 := by linarith
  have hD : ∀ x ∈ Set.Icc (0 : ℝ) M, ∀ z : ℕ, |g x z - h x z| ≤ supDist M g h := by
    intro x hx z
    unfold supDist
    refine le_ciSup (f := fun p : Set.Icc (0 : ℝ) M × ℕ => |g p.1 p.2 - h p.1 p.2|) ⟨M, ?_⟩ (⟨x, hx⟩, z)
    rintro _ ⟨p, rfl⟩
    have a := hg.1 p.1 p.1.2 p.2
    have b := hh.1 p.1 p.1.2 p.2
    rw [Set.mem_Icc] at a b
    simp only
    rw [abs_le]; constructor <;> linarith
  have hDnn : 0 ≤ supDist M g h := le_trans (abs_nonneg _) (hD 0 h0 0)
  have hit : ∀ φ : ℝ → ℕ → ℝ, InClass M L1 L2 φ → ∀ s, iter φ 0 y s ∈ Set.Icc (0 : ℝ) M := by
    intro φ hφ s
    induction s with
    | zero => exact hφ.1 0 h0 _
    | succ s ih => exact hφ.1 _ ih _
  have he : ∀ s, |iter g 0 y s - iter h 0 y s| ≤ supDist M g h / (1 - L1) := by
    intro s
    induction s with
    | zero =>
      simp only [iter]
      rw [le_div_iff₀ h1L]
      have := hD 0 h0 (y 0)
      nlinarith [mul_nonneg hL1 (abs_nonneg (g 0 (y 0) - h 0 (y 0)))]
    | succ s ih =>
      simp only [iter]
      have a1 := hg.2 (iter g 0 y s) (hit g hg s) (iter h 0 y s) (hit h hh s) (y (s + 1)) (y (s + 1))
      simp only [sub_self, abs_zero, mul_zero, add_zero] at a1
      have a2 := hD (iter h 0 y s) (hit h hh s) (y (s + 1))
      calc _ ≤ |g (iter g 0 y s) (y (s + 1)) - g (iter h 0 y s) (y (s + 1))| +
            |g (iter h 0 y s) (y (s + 1)) - h (iter h 0 y s) (y (s + 1))| := abs_sub_le _ _ _
        _ ≤ L1 * (supDist M g h / (1 - L1)) + supDist M g h := by
            have := mul_le_mul_of_nonneg_left ih hL1
            linarith
        _ = supDist M g h / (1 - L1) := by field_simp; ring
  have hG := hit g hg t
  have hH := hit h hh t
  rw [Set.mem_Icc] at hG hH
  have hyn : (0 : ℝ) ≤ yn := Nat.cast_nonneg yn
  unfold f
  have eq : ((yn : ℝ) - iter m 0 y t) ^ 2 - ((yn : ℝ) - iter g 0 y t) ^ 2 -
      (((yn : ℝ) - iter m 0 y t) ^ 2 - ((yn : ℝ) - iter h 0 y t) ^ 2) =
      (iter g 0 y t - iter h 0 y t) * (2 * yn - iter g 0 y t - iter h 0 y t) := by ring
  rw [eq, abs_mul]
  have hb : |2 * (yn : ℝ) - iter g 0 y t - iter h 0 y t| ≤ 2 * ((yn : ℝ) + M) := by
    rw [abs_le]; constructor <;> linarith
  calc _ ≤ supDist M g h / (1 - L1) * (2 * ((yn : ℝ) + M)) :=
        mul_le_mul (he t) hb (abs_nonneg _) (by positivity)
    _ = _ := by ring
