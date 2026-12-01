import OMAStatements.S_arxiv_2402_15311
import Mathlib

open Filter Topology Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15311.main := by
  intro V _ N a u v du dv ha hu hv hineq h0
  let w : ℝ → V → ℝ := fun t i => u t i - v t i
  have hw : ∀ t, 0 ≤ t → ∀ i, HasDerivWithinAt (fun s => w s i) (du t i - dv t i) (Ici 0) t :=
    fun t ht i => (hu t ht i).sub (hv t ht i)
  have hpos : ∀ t, 0 ≤ t → ∀ i, (∀ j, 0 ≤ w t j) → w t i = 0 → 0 < du t i - dv t i := by
    intro t ht i hall hi
    have h1 := hineq t ht i
    have hsum : 0 ≤ ∑ j ∈ N i, a t i j * (w t j - w t i) :=
      Finset.sum_nonneg fun j hj => mul_nonneg (ha t ht i j hj) (by rw [hi, sub_zero]; exact hall j)
    have e : ∑ j ∈ N i, a t i j * (u t j - u t i) - ∑ j ∈ N i, a t i j * (v t j - v t i) =
        ∑ j ∈ N i, a t i j * (w t j - w t i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [w]
      ring
    linarith
  have hcont : ∀ t, 0 ≤ t → ∀ i, ContinuousWithinAt (fun s => w s i) (Ici 0) t :=
    fun t ht i => (hw t ht i).continuousWithinAt
  by_contra hcon
  push_neg at hcon
  obtain ⟨t0, ht0, i0, hi0⟩ := hcon
  let S : Set ℝ := {t | 0 ≤ t ∧ ∃ i, w t i < 0}
  have hSne : S.Nonempty := ⟨t0, ht0, i0, by simp only [w]; linarith⟩
  have hSbdd : BddBelow S := ⟨0, fun t ht => ht.1⟩
  set τ := sInf S with hτ
  have hτ0 : 0 ≤ τ := le_csInf hSne fun t ht => ht.1
  have hbelow : ∀ t, 0 ≤ t → t < τ → ∀ j, 0 ≤ w t j := by
    intro t ht htτ j
    by_contra h
    push_neg at h
    have : τ ≤ t := csInf_le hSbdd ⟨ht, j, h⟩
    linarith
  have hA : ∀ j, 0 ≤ w τ j := by
    intro j
    by_contra h
    push_neg at h
    rcases eq_or_lt_of_le hτ0 with h0' | hτpos
    · rw [← h0'] at h
      have := h0 j
      simp only [w] at h
      linarith
    · have hev : ∀ᶠ s in 𝓝[Ici 0] τ, w s j < 0 := (hcont τ hτ0 j).eventually (Iio_mem_nhds h)
      obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
      have hs1 : max 0 (τ - ε / 2) ∈ Metric.ball τ ε ∩ Ici 0 := by
        refine ⟨?_, show (0:ℝ) ≤ max 0 (τ - ε / 2) from le_max_left _ _⟩
        rw [Metric.mem_ball, Real.dist_eq]
        rcases le_total 0 (τ - ε / 2) with hh | hh
        · rw [max_eq_right hh, abs_lt]
          constructor <;> linarith
        · rw [max_eq_left hh, abs_lt]
          constructor <;> linarith
      have hs2 : max 0 (τ - ε / 2) < τ := max_lt hτpos (by linarith)
      have := hsub hs1
      have := hbelow _ (le_max_left _ _) hs2 j
      simp only [mem_setOf_eq] at *
      linarith
  have hB : ∀ j, ∀ᶠ s in 𝓝[>] τ, 0 ≤ w s j := by
    intro j
    have hsubset : Ioi τ ⊆ Ici (0 : ℝ) := fun s hs => le_trans hτ0 (le_of_lt hs)
    rcases eq_or_lt_of_le (hA j) with hz | hp
    · have hd := hpos τ hτ0 j hA hz.symm
      have hder := (hw τ hτ0 j).mono hsubset
      have hsl := hasDerivWithinAt_iff_tendsto_slope.1 hder
      rw [diff_singleton_eq_self (show τ ∉ Ioi τ from lt_irrefl τ)] at hsl
      have hev : ∀ᶠ s in 𝓝[>] τ, 0 < slope (fun s => w s j) τ s := hsl.eventually (Ioi_mem_nhds hd)
      filter_upwards [hev, self_mem_nhdsWithin] with s hs hsτ
      rw [slope_def_field] at hs
      have hst : 0 < s - τ := sub_pos.2 hsτ
      have := (div_pos_iff_of_pos_right hst).1 hs
      rw [← hz] at this
      linarith
    · have hev : ∀ᶠ s in 𝓝[Ici 0] τ, 0 < w s j := (hcont τ hτ0 j).eventually (Ioi_mem_nhds hp)
      exact (hev.filter_mono (nhdsWithin_mono τ hsubset)).mono fun s hs => hs.le
  have hall : ∀ᶠ s in 𝓝[>] τ, ∀ j, 0 ≤ w s j := Filter.eventually_all.2 hB
  obtain ⟨ub, hub, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hall
  have hle : ub ≤ τ := by
    apply le_csInf hSne
    rintro t ⟨ht, j, hj⟩
    by_contra hlt
    push_neg at hlt
    have hτt : τ ≤ t := csInf_le hSbdd ⟨ht, j, hj⟩
    rcases eq_or_lt_of_le hτt with heq | hgt
    · rw [← heq] at hj
      have := hA j
      linarith
    · have := hIoo ⟨hgt, hlt⟩ j
      linarith
  exact absurd hub (not_lt.2 hle)
