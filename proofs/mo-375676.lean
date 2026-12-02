import OMAStatements.S_mo_375676
import Mathlib

namespace OMA.H375676

open MeasureTheory ZeroAtInfty Filter Topology Metric

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def phi {n : ℕ} (m : ℕ) (x : E n) : ℝ := max 0 (min 1 ((m : ℝ) + 1 - ‖x‖))

lemma phi_cont {n : ℕ} (m : ℕ) : Continuous (phi (n := n) m) := by
  unfold phi; fun_prop

lemma phi_nonneg {n : ℕ} (m : ℕ) (x : E n) : 0 ≤ phi m x := le_max_left _ _

lemma phi_le_one {n : ℕ} (m : ℕ) (x : E n) : phi m x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma phi_eq_one {n : ℕ} (m : ℕ) (x : E n) (hx : ‖x‖ ≤ m) : phi m x = 1 := by
  unfold phi; rw [min_eq_left (by linarith)]; simp

lemma phi_eq_zero {n : ℕ} (m : ℕ) (x : E n) (hx : (m : ℝ) + 1 ≤ ‖x‖) : phi m x = 0 := by
  unfold phi; rw [min_eq_right (by linarith)]; exact max_eq_left (by linarith)

noncomputable def cut {n : ℕ} (m : ℕ) (h : C(E n, ℝ)) : C₀(E n, ℝ) where
  toFun x := phi m x * h x
  continuous_toFun := (phi_cont m).mul h.continuous
  zero_at_infty' := by
    have hc : HasCompactSupport (fun x => phi (n := n) m x * h x) := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : E n) ((m : ℝ) + 1)) ?_
      intro x hx
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      rw [phi_eq_zero m x hx.le, zero_mul]
    exact hc.is_zero_at_infty

theorem sep (n : ℕ) : TopologicalSpace.SeparableSpace C₀(E n, ℝ) := by
  obtain ⟨T, hTc, hTd⟩ := TopologicalSpace.exists_countable_dense C(E n, ℝ)
  haveI := hTc.to_subtype
  refine ⟨⟨Set.range (fun p : ℕ × T => cut p.1 (p.2 : C(E n, ℝ))), Set.countable_range _, ?_⟩⟩
  · rw [Metric.dense_iff]
    intro f r hr
    set ε := r / 3 with hε
    have hε0 : 0 < ε := by positivity
    -- tail bound
    have ht : ∀ᶠ x in cocompact (E n), dist (f x) 0 < ε :=
      (f.zero_at_infty'.eventually (Metric.ball_mem_nhds 0 hε0))
    rw [Filter.Eventually, Filter.mem_cocompact] at ht
    obtain ⟨K, hK, hKs⟩ := ht
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E n)
    obtain ⟨m, hm⟩ := exists_nat_gt R
    have tail : ∀ x : E n, (m : ℝ) < ‖x‖ → |f x| < ε := by
      intro x hx
      have : x ∈ Kᶜ := by
        intro hxK
        have := hR hxK
        simp only [Metric.mem_closedBall, dist_zero_right] at this
        linarith
      have := hKs this
      simpa [Real.dist_eq] using this
    -- approximation on the compact ball
    set B : Set (E n) := Metric.closedBall 0 ((m : ℝ) + 1)
    haveI : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hopen : IsOpen ((fun F : C(E n, ℝ) => F.restrict B) ⁻¹'
        Metric.ball ((f : C(E n, ℝ)).restrict B) ε) :=
      Metric.isOpen_ball.preimage (ContinuousMap.continuous_restrict B)
    obtain ⟨h, hhU, hhT⟩ := hTd.inter_open_nonempty _ hopen ⟨f, Metric.mem_ball_self hε0⟩
    have happrox : ∀ x : E n, ‖x‖ ≤ (m : ℝ) + 1 → |h x - f x| < ε := by
      intro x hx
      have hxB : x ∈ B := by simpa [B] using hx
      have h1 := ContinuousMap.dist_apply_le_dist (f := h.restrict B)
        (g := (f : C(E n, ℝ)).restrict B) ⟨x, hxB⟩
      have h2 : dist (h.restrict B) ((f : C(E n, ℝ)).restrict B) < ε := hhU
      have : dist (h x) (f x) < ε := lt_of_le_of_lt h1 h2
      simpa [Real.dist_eq] using this
    refine ⟨cut m h, ?_, ⟨(m, ⟨h, hhT⟩), rfl⟩⟩
    rw [Metric.mem_ball, ← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
    have hle : dist (cut m h).toBCF f.toBCF ≤ 2 * ε := by
      refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun x => ?_
      change dist (phi m x * h x) (f x) ≤ 2 * ε
      rw [Real.dist_eq]
      have e : phi m x * h x - f x = phi m x * (h x - f x) - (1 - phi m x) * f x := by ring
      rw [e]
      have p0 := phi_nonneg m x
      have p1 := phi_le_one m x
      have A : |phi m x * (h x - f x)| ≤ ε := by
        rw [abs_mul, abs_of_nonneg p0]
        by_cases hx : ‖x‖ ≤ (m : ℝ) + 1
        · have := happrox x hx
          nlinarith [abs_nonneg (h x - f x)]
        · rw [phi_eq_zero m x (le_of_lt (not_le.mp hx))]; simp; exact hε0.le
      have Bd : |(1 - phi m x) * f x| ≤ ε := by
        rw [abs_mul, abs_of_nonneg (by linarith)]
        by_cases hx : ‖x‖ ≤ (m : ℝ)
        · rw [phi_eq_one m x hx]; simp; exact hε0.le
        · have := tail x (not_le.mp hx)
          nlinarith [abs_nonneg (f x)]
      calc |phi m x * (h x - f x) - (1 - phi m x) * f x|
          ≤ |phi m x * (h x - f x)| + |(1 - phi m x) * f x| := abs_sub _ _
        _ ≤ 2 * ε := by linarith
    linarith

end OMA.H375676

open MeasureTheory TopologicalSpace ZeroAtInfty in
theorem OMA.solution : type_of% @OMA.S_mo_375676.main := by
  intro n Ω _
  have := OMA.H375676.sep n
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  have : SecondCountableTopology (Lp (C₀(EuclideanSpace ℝ (Fin n), ℝ)) 1 (volume.restrict Ω)) :=
    MeasureTheory.Lp.SecondCountableTopology
  infer_instance
