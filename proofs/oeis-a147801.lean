import OMAStatements.S_oeis_a147801
import Mathlib

open OMA.S_oeis_a147801

theorem OMA.solution : type_of% @OMA.S_oeis_a147801.main := by
  intro n hn
  have h1 : (1 : ℕ) ∈ splits n := by
    refine ⟨by norm_num, ?_, by norm_num⟩
    have : 3 ^ 1 ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  have hK : (kernelValue n '' splits n).Nonempty := ⟨_, Set.mem_image_of_mem _ h1⟩
  obtain ⟨m0, hm0, hm0e⟩ := Nat.sInf_mem hK
  have hmin : ∀ j ∈ splits n, kernelValue n m0 ≤ kernelValue n j := by
    intro j hj
    rw [hm0e]
    exact Nat.sInf_le (Set.mem_image_of_mem _ hj)
  have hM : {m ∈ splits n | ∀ j ∈ splits n, kernelValue n m ≤ kernelValue n j}.Nonempty :=
    ⟨m0, hm0, hmin⟩
  obtain ⟨hs, hle⟩ := Nat.sInf_mem hM
  apply le_antisymm
  · have := hle m0 hm0
    rw [hm0e] at this
    exact this
  · exact Nat.sInf_le (Set.mem_image_of_mem _ hs)
