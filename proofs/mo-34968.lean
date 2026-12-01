import OMAStatements.S_mo_34968
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_34968.main := by
  refine ⟨fun E _ _ x y h => ?_, ⟨1, -1, by norm_num, by norm_num⟩⟩
  have hp := norm_add_sq_real x (-y)
  have hq := norm_sub_sq_real x y
  have hpar : ‖x - y‖ ^ 2 + ‖x + y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    rw [norm_sub_sq_real, norm_add_sq_real]
    ring
  have h4 : ‖x - y‖ ^ 2 ≤ 2 ^ 2 := by nlinarith [sq_nonneg ‖x + y‖]
  exact abs_le_of_sq_le_sq' h4 (by norm_num) |>.2 |> fun h' => by
    have := norm_nonneg (x - y)
    nlinarith [sq_nonneg (‖x - y‖ - 2), sq_nonneg (‖x - y‖ + 2)]
