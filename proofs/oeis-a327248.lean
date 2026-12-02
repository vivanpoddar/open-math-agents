import OMAStatements.S_oeis_a327248
import Mathlib

namespace OMA.H327248

open OMA.S_oeis_a327248

lemma cassini (m : ℕ) :
    pell (m + 1) ^ 2 - 2 * pell (m + 1) * pell m - pell m ^ 2 = (-1) ^ m := by
  induction m with
  | zero => simp [pell]
  | succ m ih =>
    have e : pell (m + 1 + 1) = 2 * pell (m + 1) + pell m := rfl
    rw [e, pow_succ]
    linear_combination (-1) * ih

lemma mono (m : ℕ) : 0 ≤ pell m ∧ pell m ≤ pell (m + 1) := by
  induction m with
  | zero => simp [pell]
  | succ m ih =>
    have e : pell (m + 1 + 1) = 2 * pell (m + 1) + pell m := rfl
    constructor
    · linarith [ih.1, ih.2]
    · rw [e]; linarith [ih.1, ih.2]

lemma monotone_pell : Monotone pell := monotone_nat_of_le_succ (fun m => (mono m).2)

end OMA.H327248

open OMA.S_oeis_a327248 OMA.H327248 in
theorem OMA.solution : type_of% @OMA.S_oeis_a327248.main := by
  intro n hn
  have hx : 2 ≤ x n := by
    unfold x
    have h2 : pell 2 = 2 := rfl
    have := monotone_pell (show 2 ≤ 2 * n + 1 by omega)
    linarith
  refine ⟨x n ^ 2 - 1, 1, by nlinarith, one_pos, by ring, ?_⟩
  have hc := cassini (2 * n)
  rw [pow_mul] at hc
  norm_num at hc
  unfold z x
  linear_combination -hc
