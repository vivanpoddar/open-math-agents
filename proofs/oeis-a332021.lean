import OMAStatements.S_oeis_a332021
import Mathlib

open OMA.S_oeis_a332021 in
theorem OMA.solution : type_of% @OMA.S_oeis_a332021.main := by
  classical
  intro h
  have hne : ∀ m : ℕ, 1 ≤ m → (m : ZMod (primeAt m)) ≠ 0 := by
    intro m hm
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have hlt : m < primeAt m := by
      have := Nat.add_two_le_nth_prime (m - 1)
      unfold primeAt; omega
    exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  have hcount : ∀ x : ℝ, (nonresidueCount x : ℝ) = (⌊x⌋₊ : ℝ) - (residueCount x : ℝ) := by
    intro x
    have hf : (Finset.Icc 1 ⌊x⌋₊).filter nonresidue =
        (Finset.Icc 1 ⌊x⌋₊).filter (fun m => ¬ residue m) := by
      apply Finset.filter_congr
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
      exact ⟨fun h => h.2, fun h => ⟨hne m hm1, h⟩⟩
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 ⌊x⌋₊) (p := residue)
    have hc : nonresidueCount x + residueCount x = ⌊x⌋₊ := by
      unfold nonresidueCount residueCount
      rw [hf]
      have hI : (Finset.Icc 1 ⌊x⌋₊).card = ⌊x⌋₊ := by simp
      omega
    rw [eq_sub_iff_add_eq]; exact_mod_cast hc
  have hlim := (tendsto_nat_floor_div_atTop (R := ℝ)).sub h
  norm_num at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  rw [hcount, sub_div]
