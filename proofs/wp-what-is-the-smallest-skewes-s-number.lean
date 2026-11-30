import OMAStatements.S_wp_what_is_the_smallest_skewes_s_number
import Mathlib

namespace OMASkewesAux

open Filter Asymptotics Topology

theorem bigO : (fun x : ℝ => (x - 1)⁻¹) =O[𝓝[≠] (1 : ℝ)] (fun t : ℝ => 1 / Real.log t) := by
  have hd : HasDerivAt Real.log ((1 : ℝ)⁻¹) 1 := Real.hasDerivAt_log one_ne_zero
  have h1 : (fun x : ℝ => Real.log x - Real.log 1) =O[𝓝 (1 : ℝ)] (fun x : ℝ => x - 1) :=
    hd.isBigO_sub
  have h2 : (fun x : ℝ => Real.log x) =O[𝓝[≠] (1 : ℝ)] (fun x : ℝ => x - 1) := by
    simpa using h1.mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ x in 𝓝[≠] (1 : ℝ), 0 < x :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have h0 : ∀ᶠ x in 𝓝[≠] (1 : ℝ), Real.log x = 0 → x - 1 = 0 := by
    filter_upwards [hpos, self_mem_nhdsWithin] with x hx hne
    intro hl
    rcases Real.log_eq_zero.1 hl with h | h | h
    · linarith
    · simp [h]
    · linarith
  simpa [one_div] using h2.inv_rev h0

theorem notInt (b : ℝ) (hb : b ≤ 1) :
    ¬ IntervalIntegrable (fun t : ℝ => 1 / Real.log t) MeasureTheory.volume 2 b :=
  not_intervalIntegrable_of_sub_inv_isBigO_punctured bigO (by linarith)
    (by rw [Set.mem_uIcc]; right; constructor <;> linarith)

theorem li_eq_zero (b : ℝ) (hb : b ≤ 1) : OMA.S_wp_what_is_the_smallest_skewes_s_number.li b = 0 :=
  intervalIntegral.integral_undef (notInt b hb)

end OMASkewesAux

open OMA.S_wp_what_is_the_smallest_skewes_s_number in
theorem OMA.solution : type_of% @OMA.S_wp_what_is_the_smallest_skewes_s_number.main := by
  have hli2 : li (2 : ℝ) = 0 := intervalIntegral.integral_same
  have hpc2 : Nat.primeCounting 2 = 1 := by decide
  have hpc1 : Nat.primeCounting 1 = 0 := by decide
  have hpc0 : Nat.primeCounting 0 = 0 := by decide
  have hmem : (2 : ℕ) ∈ setOf (fun x : ℕ => (Nat.primeCounting x : ℝ) > li (x : ℝ)) := by
    show (Nat.primeCounting 2 : ℝ) > li ((2 : ℕ) : ℝ)
    rw [hpc2]; push_cast; rw [hli2]; norm_num
  have hlow : ∀ y : ℕ, y < 2 → (Nat.primeCounting y : ℝ) ≤ li (y : ℝ) := by
    intro y hy
    interval_cases y
    · rw [hpc0, OMASkewesAux.li_eq_zero _ (by norm_num)]; norm_num
    · rw [hpc1, OMASkewesAux.li_eq_zero _ (by norm_num)]; norm_num
  have hsk : skewesNumber = 2 := by
    apply le_antisymm (Nat.sInf_le hmem)
    by_contra h
    push_neg at h
    have hin := Nat.sInf_mem ⟨2, hmem⟩
    have := hlow _ h
    exact absurd this (not_le.2 hin)
  rw [hsk]
  refine ⟨hlow, ?_⟩
  rw [hpc2]; push_cast; rw [hli2]; norm_num
