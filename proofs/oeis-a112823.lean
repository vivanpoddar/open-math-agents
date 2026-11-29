import OMAStatements.S_oeis_a112823
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a112823.main := by
  intro h N hN hev
  obtain ⟨k, hk⟩ := hev
  obtain ⟨m, hm, _⟩ := h k (by omega)
  obtain ⟨_, hp, q, hq, e⟩ := hm
  exact ⟨m, q, hp, hq, by omega⟩
