import OMAStatements.S_oeis_a056169
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a056169.main := by
  intro n
  exact Finset.card_filter_le _ _
