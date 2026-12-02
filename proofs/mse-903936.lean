import OMAStatements.S_mse_903936
import Mathlib

open OMA.S_mse_903936 in
theorem OMA.solution : type_of% @OMA.S_mse_903936.main := by
  refine ⟨?_, by decide, by decide⟩
  intro V prec dur dl v lo hi hlo hhi hbd delay
  constructor
  · rintro ⟨s, hs, hsv⟩
    have := hbd s hs
    constructor <;> linarith [this.1, this.2]
  · rintro ⟨h0, h1⟩
    have hle : lo v ≤ hi v := (hbd lo hlo).2
    by_cases heq : hi v - lo v = 0
    · refine ⟨lo, hlo, ?_⟩
      have : delay = 0 := by linarith
      rw [this, add_zero]
    · have hpos : 0 < hi v - lo v := lt_of_le_of_ne (by linarith) (Ne.symm heq)
      set t := delay / (hi v - lo v) with ht
      have ht0 : 0 ≤ t := div_nonneg h0 hpos.le
      have ht1 : t ≤ 1 := (div_le_one hpos).mpr h1
      refine ⟨fun w => (1 - t) * lo w + t * hi w, ⟨?_, ?_⟩, ?_⟩
      · intro w
        obtain ⟨a1, a2⟩ := hlo.1 w
        obtain ⟨b1, b2⟩ := hhi.1 w
        constructor
        · nlinarith
        · nlinarith
      · intro u w huw
        have a := hlo.2 u w huw
        have b := hhi.2 u w huw
        nlinarith
      · simp only
        rw [ht]
        field_simp
        ring
