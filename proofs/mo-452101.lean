import OMAStatements.S_mo_452101
import Mathlib

namespace OMA.P_mo_452101

theorem key (x y : ℂ) (hb : 1 < ‖y‖) (hab : ‖y‖ < ‖x‖) :
    Summable (fun i : ℕ => ‖1 / (x ^ (i + 1) - y ^ (i + 1))‖) := by
  set a := ‖x‖ with ha
  set b := ‖y‖ with hbdef
  have ha1 : 1 < a := lt_trans hb hab
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hgeo : Summable (fun i : ℕ => (1 / (a - b)) * (1 / a) ^ i) :=
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one ha0).2 ha1)).mul_left _
  refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => ?_) hgeo
  have hpow : b ^ i ≤ a ^ i := pow_le_pow_left₀ hb0.le hab.le i
  have hlow : a ^ i * (a - b) ≤ ‖x ^ (i + 1) - y ^ (i + 1)‖ := by
    have h1 : ‖x ^ (i + 1)‖ - ‖y ^ (i + 1)‖ ≤ ‖x ^ (i + 1) - y ^ (i + 1)‖ :=
      norm_sub_norm_le _ _
    rw [norm_pow, norm_pow] at h1
    have h2 : a ^ i * (a - b) ≤ a ^ (i + 1) - b ^ (i + 1) := by
      rw [pow_succ, pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right hpow hb0.le]
    linarith
  have hpos : 0 < a ^ i * (a - b) := mul_pos (pow_pos ha0 i) (by linarith)
  rw [norm_div, norm_one]
  calc 1 / ‖x ^ (i + 1) - y ^ (i + 1)‖ ≤ 1 / (a ^ i * (a - b)) :=
        one_div_le_one_div_of_le hpos hlow
    _ = (1 / (a - b)) * (1 / a) ^ i := by
        rw [one_div_pow]; field_simp

end OMA.P_mo_452101

open OMA.P_mo_452101

theorem OMA.solution : type_of% @OMA.S_mo_452101.main := by
  intro x y hx hy hne
  have hs : Summable (fun i : ℕ => ‖1 / (x ^ (i + 1) - y ^ (i + 1))‖) := by
    rcases lt_or_gt_of_ne hne with h | h
    · refine (key y x hx h).congr (fun i => ?_)
      rw [← neg_sub, one_div_neg_eq_neg_one_div, norm_neg]
    · exact key x y hy h
  exact ⟨hs.of_norm, hs⟩
