import OMAStatements.S_oeis_a007008
import Mathlib

open OMA.S_oeis_a007008

theorem OMA.solution : type_of% @OMA.S_oeis_a007008.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold a a000346
  rw [show 2 * (m + 1) + 1 - 1 = 2 * m + 2 from by omega, show (2 * m + 2) / 2 = m + 1 from by omega,
    show m + 1 - 1 = m from by omega]
  have e1 : 2 ^ (2 * (m + 1) + 1) / 4 = 2 ^ (2 * m + 1) := by
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 from by ring, pow_add]
    norm_num
  have e2 : (2 * m + 2).choose (m + 1) / 2 = (2 * m + 1).choose m := by
    have h1 : (2 * m + 2).choose (m + 1) = (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) :=
      Nat.choose_succ_succ (2 * m + 1) m
    have h2 := Nat.choose_symm_half m
    omega
  rw [e1, e2]
