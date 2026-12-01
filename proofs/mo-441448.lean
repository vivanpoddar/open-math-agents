import OMAStatements.S_mo_441448
import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace OMA.P_mo_441448

/-- Transfer of a limit along closed balls to open balls. -/
theorem open_of_closed (μ ρ : Measure ℝ) [IsFiniteMeasure ρ] (x : ℝ) (L : ENNReal)
    (hpos : ∀ r, 0 < r → μ (Metric.closedBall x r) ≠ 0)
    (h : Tendsto (fun r => ρ (Metric.closedBall x r) / μ (Metric.closedBall x r)) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun r => ρ (Metric.ball x r) / μ (Metric.ball x r)) (𝓝[>] 0) (𝓝 L) := by
  rw [(closed_nhds_basis L).tendsto_right_iff]
  rintro s ⟨hs, hsc⟩
  have hev := h hs
  rw [Filter.mem_map, mem_nhdsGT_iff_exists_Ioo_subset] at hev
  obtain ⟨δ, hδ, hsub⟩ := hev
  rw [Filter.Eventually, mem_nhdsGT_iff_exists_Ioo_subset]
  refine ⟨δ, hδ, fun ε hε => ?_⟩
  obtain ⟨hε0, hεδ⟩ := hε
  -- radii increasing to ε
  set rr : ℕ → ℝ := fun n => ε - ε / ((n : ℝ) + 2) with hrr
  have hrr_pos : ∀ n, 0 < rr n := by
    intro n
    have : ε / ((n : ℝ) + 2) < ε := div_lt_self hε0 (by linarith [n.cast_nonneg (α := ℝ)])
    simp only [hrr]; linarith
  have hrr_lt : ∀ n, rr n < ε := by
    intro n
    have : 0 < ε / ((n : ℝ) + 2) := div_pos hε0 (by positivity)
    simp only [hrr]; linarith
  have hmono : Monotone (fun n => Metric.closedBall x (rr n)) := by
    intro m n hmn
    apply Metric.closedBall_subset_closedBall
    simp only [hrr]
    have : ε / ((n : ℝ) + 2) ≤ ε / ((m : ℝ) + 2) := by
      apply div_le_div_of_nonneg_left hε0.le (by positivity)
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      linarith
    linarith
  have hU : (⋃ n, Metric.closedBall x (rr n)) = Metric.ball x ε := by
    ext y
    simp only [Set.mem_iUnion, Metric.mem_closedBall, Metric.mem_ball]
    constructor
    · rintro ⟨n, hn⟩; exact lt_of_le_of_lt hn (hrr_lt n)
    · intro hy
      -- choose n with dist y x ≤ ε - ε/(n+2)
      have hgap : 0 < ε - dist y x := by linarith
      obtain ⟨n, hn⟩ := exists_nat_gt (ε / (ε - dist y x))
      refine ⟨n, ?_⟩
      simp only [hrr]
      have h1 : ε / ((n : ℝ) + 2) ≤ ε - dist y x := by
        rw [div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ hgap] at hn
        nlinarith
      linarith
  have tμ : Tendsto (fun n => μ (Metric.closedBall x (rr n))) atTop (𝓝 (μ (Metric.ball x ε))) := by
    rw [← hU]; exact tendsto_measure_iUnion_atTop hmono
  have tρ : Tendsto (fun n => ρ (Metric.closedBall x (rr n))) atTop (𝓝 (ρ (Metric.ball x ε))) := by
    rw [← hU]; exact tendsto_measure_iUnion_atTop hmono
  have hball_pos : μ (Metric.ball x ε) ≠ 0 := by
    intro h0
    apply hpos (rr 0) (hrr_pos 0)
    exact measure_mono_null (Metric.closedBall_subset_ball (hrr_lt 0)) h0
  have tdiv := ENNReal.Tendsto.div tρ (Or.inr hball_pos) tμ (Or.inr (measure_ne_top ρ _))
  apply hsc.mem_of_tendsto tdiv
  exact Eventually.of_forall (fun n => hsub ⟨hrr_pos n, lt_trans (hrr_lt n) hεδ⟩)

end OMA.P_mo_441448

theorem OMA.solution : type_of% @OMA.S_mo_441448.main := by
  intro Ω _ P _ X Y hX hY C hC
  set μ : Measure ℝ := P.map X with hμ
  set k := condDistrib Y X P with hk
  set d : ℝ → ENNReal := fun x => k x C with hd_def
  have hd : Measurable d := k.measurable_coe hC
  have hd1 : ∀ x, d x ≤ 1 := fun x => prob_le_one
  set ρ : Measure ℝ := μ.withDensity d with hρ
  haveI : IsFiniteMeasure ρ := by
    apply isFiniteMeasure_withDensity
    apply ne_top_of_le_ne_top (measure_ne_top μ Set.univ)
    calc ∫⁻ x, d x ∂μ ≤ ∫⁻ _, 1 ∂μ := lintegral_mono hd1
      _ = μ Set.univ := by rw [lintegral_one]
  have hρA : ∀ A, MeasurableSet A → ρ A = P ({ω | Y ω ∈ C} ∩ {ω | X ω ∈ A}) := by
    intro A hA
    rw [hρ, withDensity_apply _ hA, ← Measure.compProd_apply_prod hA hC, hμ, hk,
      compProd_map_condDistrib hY.aemeasurable, Measure.map_apply (hX.prodMk hY) (hA.prod hC)]
    congr 1
    ext ω
    simp [and_comm]
  have hμA : ∀ A, MeasurableSet A → μ A = P {ω | X ω ∈ A} := fun A hA => by
    rw [hμ, Measure.map_apply hX hA]; rfl
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv ρ μ, Measure.rnDeriv_withDensity μ hd,
    Besicovitch.ae_tendsto_rnDeriv μ μ, Measure.rnDeriv_self μ] with x hx1 hx2 hx3 hx4
  have hpos : ∀ r, 0 < r → μ (Metric.closedBall x r) ≠ 0 := by
    intro r hr h0
    have hzero : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        μ (Metric.closedBall x s) / μ (Metric.closedBall x s) = 0 := by
      rw [Filter.Eventually, mem_nhdsGT_iff_exists_Ioo_subset]
      refine ⟨r, hr, fun s hs => ?_⟩
      have : μ (Metric.closedBall x s) = 0 :=
        measure_mono_null (Metric.closedBall_subset_closedBall hs.2.le) h0
      simp [this]
    have hlim : Tendsto (fun s => μ (Metric.closedBall x s) / μ (Metric.closedBall x s))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_const_nhds.congr' (hzero.mono fun s hs => hs.symm)
    have := tendsto_nhds_unique hx3 hlim
    rw [hx4] at this
    simp at this
  have hopen := OMA.P_mo_441448.open_of_closed μ ρ x (d x) hpos (by rw [← hx2]; exact hx1)
  have hfin : d x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hd1 x)
  have hreal := (ENNReal.tendsto_toReal hfin).comp hopen
  refine hreal.congr' (Eventually.of_forall fun ε => ?_)
  simp only [Function.comp_apply]
  rw [ENNReal.toReal_div, hρA _ Metric.isOpen_ball.measurableSet,
    hμA _ Metric.isOpen_ball.measurableSet]
  rfl
