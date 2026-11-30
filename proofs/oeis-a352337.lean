import OMAStatements.S_oeis_a352337
import Mathlib

open OMA.S_oeis_a352337 in
theorem OMA.solution : type_of% @OMA.S_oeis_a352337.main := by
  intro hyp m hm ⟨j, hj, hA⟩
  have ex : ∃ k, step^[k] m = 1 := ⟨j - 1, hA⟩
  classical
  have hspec : step^[Nat.find ex] m = 1 := Nat.find_spec ex
  rcases Nat.eq_zero_or_pos (Nat.find ex) with h0 | h0
  · rw [h0] at hspec
    simp at hspec
    omega
  obtain ⟨k, hk⟩ : ∃ k, Nat.find ex = k + 1 := ⟨Nat.find ex - 1, by omega⟩
  have hmin : step^[k] m ≠ 1 := Nat.find_min ex (show k < Nat.find ex by omega)
  rw [hk] at hspec
  rw [Function.iterate_succ_apply'] at hspec
  set x := step^[k] m with hx
  have hxpos : 0 < x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · rw [h] at hspec
      simp [step] at hspec
    · exact h
  obtain ⟨r, hr⟩ := hyp x hxpos hspec
  refine ⟨k + 1, r, by omega, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos r with h | h
    · rw [h] at hr
      exact absurd hr hmin
    · exact h
  · show step^[k + 1 - 1] m = 2 ^ r
    simpa using hr
