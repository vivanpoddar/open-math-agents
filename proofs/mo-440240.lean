import OMAStatements.S_mo_440240
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_440240.main := by
  intro f g x f1 f2 g1 g2 hf hf' hg hg'
  have h := (hf.mul hg').sub (hg.mul hf')
  exact h.congr_deriv (by rw [hf.deriv, hg.deriv]; ring)
