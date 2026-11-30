import OMAStatements.S_oeis_a216714
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a216714.main := by
  intro n hn
  unfold OMA.S_oeis_a216714.a038360 OMA.S_oeis_a216714.a216714
  rw [show n + 3 - 5 = n - 2 by omega]
