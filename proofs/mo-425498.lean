import OMAStatements.S_mo_425498
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_425498.main := by
  refine ⟨?_, ?_⟩
  · intro a b x y hx0 hx1 hy0 hy1
    have zero_case : a = 0 → b = 0 → ∃ u v : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧
        (u = v ∨ u + v = 1) ∧ a * u + b * v = a * x + b * y := by
      intro ha hb
      exact ⟨0, 0, le_refl _, zero_le_one, le_refl _, zero_le_one, Or.inl rfl, by simp [ha, hb]⟩
    have diag : 0 < a + b → 0 ≤ a * x + b * y → a * x + b * y ≤ a + b →
        ∃ u v : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧
        (u = v ∨ u + v = 1) ∧ a * u + b * v = a * x + b * y := by
      intro h h1 h2
      refine ⟨(a * x + b * y) / (a + b), (a * x + b * y) / (a + b), div_nonneg h1 h.le,
        (div_le_one h).2 h2, div_nonneg h1 h.le, (div_le_one h).2 h2, Or.inl rfl, ?_⟩
      field_simp
      try ring
    have anti : 0 < a - b → 0 ≤ a * x + b * y - b → a * x + b * y - b ≤ a - b →
        ∃ u v : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧
        (u = v ∨ u + v = 1) ∧ a * u + b * v = a * x + b * y := by
      intro h h1 h2
      have u0 : 0 ≤ (a * x + b * y - b) / (a - b) := div_nonneg h1 h.le
      have u1 : (a * x + b * y - b) / (a - b) ≤ 1 := (div_le_one h).2 h2
      refine ⟨(a * x + b * y - b) / (a - b), 1 - (a * x + b * y - b) / (a - b), u0, u1,
        by linarith, by linarith, Or.inr (by ring), ?_⟩
      field_simp
      try ring
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rcases eq_or_lt_of_le (add_nonneg ha hb) with h | h
      · exact zero_case (by linarith) (by linarith)
      · exact diag h (by positivity) (by nlinarith)
    · rcases eq_or_lt_of_le (by linarith : (0 : ℝ) ≤ a - b) with h | h
      · exact zero_case (by linarith) (by linarith)
      · exact anti h (by nlinarith) (by nlinarith)
    · rcases eq_or_lt_of_le (by linarith : (0 : ℝ) ≤ b - a) with h | h
      · exact zero_case (by linarith) (by linarith)
      · -- swap roles: use the anti-diagonal with u and v exchanged
        obtain ⟨u, v, u0, u1, v0, v1, huv, heq⟩ :
            ∃ u v : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧
            (u = v ∨ u + v = 1) ∧ b * u + a * v = b * y + a * x := by
          have u0 : 0 ≤ (b * y + a * x - a) / (b - a) := div_nonneg (by nlinarith) h.le
          have u1 : (b * y + a * x - a) / (b - a) ≤ 1 := (div_le_one h).2 (by nlinarith)
          refine ⟨(b * y + a * x - a) / (b - a), 1 - (b * y + a * x - a) / (b - a), u0, u1,
            by linarith, by linarith, Or.inr (by ring), ?_⟩
          field_simp
          try ring
        refine ⟨v, u, v0, v1, u0, u1, ?_, by linarith⟩
        rcases huv with h' | h'
        · exact Or.inl h'.symm
        · exact Or.inr (by linarith)
    · rcases eq_or_lt_of_le (by linarith : (0 : ℝ) ≤ -(a + b)) with h | h
      · exact zero_case (by linarith) (by linarith)
      · have hn : a + b < 0 := by linarith
        refine ⟨(a * x + b * y) / (a + b), (a * x + b * y) / (a + b), ?_, ?_, ?_, ?_,
          Or.inl rfl, ?_⟩
        · exact div_nonneg_of_nonpos (by nlinarith) hn.le
        · rw [div_le_one_of_neg hn]; nlinarith
        · exact div_nonneg_of_nonpos (by nlinarith) hn.le
        · rw [div_le_one_of_neg hn]; nlinarith
        · have hne : a + b ≠ 0 := hn.ne
          field_simp
          try ring
  · have h2 : Real.sqrt 2 < 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      · exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
