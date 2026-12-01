import OMAStatements.S_mo_393090
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_393090.main := by
  intro f a b x hf h0 hax hxb hcase
  rcases hcase with h | h
  · have hc : ContinuousOn (fun t => a + f t) (Set.Icc 0 1) := continuousOn_const.add hf
    have hmem : x ∈ Set.Icc ((fun t => a + f t) 0) ((fun t => a + f t) 1) := by
      refine ⟨?_, ?_⟩
      · show a + f 0 ≤ x
        rw [h0]
        linarith
      · show x ≤ a + f 1
        exact h.le
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_one hc hmem
    exact ⟨t, ht, Or.inl e.symm⟩
  · have hc : ContinuousOn (fun t => b + f t) (Set.Icc 0 1) := continuousOn_const.add hf
    have hmem : x ∈ Set.Icc ((fun t => b + f t) 1) ((fun t => b + f t) 0) := by
      refine ⟨?_, ?_⟩
      · show b + f 1 ≤ x
        exact h.le
      · show x ≤ b + f 0
        rw [h0]
        linarith
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc' zero_le_one hc hmem
    exact ⟨t, ht, Or.inr e.symm⟩
