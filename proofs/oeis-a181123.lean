import OMAStatements.S_oeis_a181123
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a181123.main := by
  refine ⟨⟨13, by norm_num, 8, 7, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  rintro z hz ⟨x, y, hy, hyx, h⟩
  have hx3 : y ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left hyx 3
  have hsum : y ^ 3 + z ^ 3 = x ^ 3 := by omega
  exact fermatLastTheoremThree y z x (by omega) (by omega) (by omega) hsum
