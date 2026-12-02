import OMAStatements.S_arxiv_2503_06459
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_06459.main := by
  intro z hz
  have he : Real.exp (-z) < 1 := by
    have := Real.exp_lt_exp.mpr (show -z < 0 by linarith)
    simpa using this
  have hep : 0 < Real.exp (-z) := Real.exp_pos _
  have hu0 : 0 < 1 - Real.exp (-z) := by linarith
  have hu1 : 1 - Real.exp (-z) < 1 := by linarith
  have hlog : Real.log (1 - Real.exp (-z)) < 0 := Real.log_neg hu0 hu1
  rw [abs_of_neg hlog]
  have h1 : 1 + z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
  have h2 : Real.exp (-z) ≤ 1 / (1 + z) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) h1
  have hb : z / (1 + z) ≤ 1 - Real.exp (-z) := by
    have : z / (1 + z) = 1 - 1 / (1 + z) := by field_simp; ring
    rw [this]; linarith
  have hl := Real.log_le_log (by positivity) hb
  have hinv : -Real.log (z / (1 + z)) = Real.log ((1 + z) / z) := by
    rw [← Real.log_inv, inv_div]
  calc -Real.log (1 - Real.exp (-z)) ≤ -Real.log (z / (1 + z)) := by linarith
    _ = Real.log ((1 + z) / z) := hinv
    _ ≤ max 1 (Real.log (2 / z)) := by
      rcases le_total z 1 with h | h
      · apply le_max_of_le_right
        apply Real.log_le_log (by positivity)
        gcongr
        linarith
      · apply le_max_of_le_left
        have h3 := Real.log_le_sub_one_of_pos (show 0 < (1 + z) / z by positivity)
        have h4 : (1 + z) / z - 1 = 1 / z := by field_simp; ring
        have h5 : 1 / z ≤ 1 := by rw [div_le_one hz]; exact h
        linarith
