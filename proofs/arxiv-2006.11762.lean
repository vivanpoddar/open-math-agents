import OMAStatements.S_arxiv_2006_11762
import Mathlib

open OMA.S_arxiv_2006_11762 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_11762.main := by
  intro d x y hxy hxy'
  have ha2 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := norm_sub_sq_real x y
  have hb2 : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * inner ℝ x y + ‖y‖ ^ 2 := norm_add_sq_real x y
  have ha : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hb : 0 < ‖x + y‖ := norm_pos_iff.mpr (fun h => hxy' (eq_neg_of_add_eq_zero_left h))
  set a := ‖x - y‖ with hadef
  set b := ‖x + y‖ with hbdef
  set p := inner ℝ x y with hpdef
  have hp : p = (b ^ 2 - a ^ 2) / 4 := by linarith
  have hny : ‖y‖ ^ 2 = (a ^ 2 + b ^ 2) / 2 - ‖x‖ ^ 2 := by linarith
  have hτ : tauMinus x y = (b - a) / (b + a) := by
    unfold tauMinus
    rw [← hpdef, ← hadef, ← hbdef, hny, hp]
    rw [div_eq_div_iff (by nlinarith) (by linarith)]
    ring
  have hab : 0 < b + a := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hp0
    have hba : b ^ 2 - a ^ 2 ≠ 0 := by intro h; apply hp0; rw [hp, h]; ring
    constructor
    · rw [hτ, hny, hp]
      rw [div_eq_div_iff hab.ne' (by intro h; apply hba; linarith)]
      ring
    · unfold calR
      rw [hτ, ← hpdef, hny, hp]
      field_simp
      ring
  · rw [hτ]
    constructor
    · rw [lt_div_iff₀ hab]; linarith
    · rw [div_lt_one hab]; linarith
  · rw [hτ]; field_simp; ring
  · rw [hτ]; field_simp; ring
  · unfold calQ calD
    rw [hτ, ← hpdef, hny, hp]
    field_simp
    ring
  · intro hF
    have h5 : calQ x y (tauMinus x y) * (a * b + ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * p ^ 2) =
        -(2 * a * b) * calD x y := by
      unfold calQ calD
      rw [hτ, ← hpdef, hny, hp]
      field_simp
      ring
    rw [div_mul_eq_mul_div, eq_div_iff hF]
    linarith
