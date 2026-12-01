import OMAStatements.S_mo_72473
import Mathlib

open MeasureTheory Set OMA.S_mo_72473

namespace OMA.P_mo_72473

lemma g_int {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ) (hf : Integrable f μ) (c a : ℝ) :
    Integrable (fun x => max (f x - a) 0 - c * max (a - f x) 0) μ :=
  ((hf.sub (integrable_const a)).pos_part).sub
    (((integrable_const a).sub hf).pos_part.const_mul c)

lemma lip {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ) (hf : Integrable f μ) (c : ℝ) (hc : 0 < c) (a b : ℝ) :
    |balance μ f c a - balance μ f c b| ≤ (1 + c) * |a - b| := by
  unfold balance
  rw [← integral_sub (g_int μ f hf c a) (g_int μ f hf c b)]
  have h := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun x => (max (f x - a) 0 - c * max (a - f x) 0) -
      (max (f x - b) 0 - c * max (b - f x) 0)) (C := (1 + c) * |a - b|)
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      have h1 := abs_max_sub_max_le_abs (f x - a) (f x - b) 0
      have h2 := abs_max_sub_max_le_abs (a - f x) (b - f x) 0
      have e1 : (f x - a) - (f x - b) = b - a := by ring
      have e2 : (a - f x) - (b - f x) = a - b := by ring
      rw [e1, abs_sub_comm b a] at h1
      rw [e2] at h2
      have e3 : (max (f x - a) 0 - c * max (a - f x) 0) - (max (f x - b) 0 - c * max (b - f x) 0)
          = (max (f x - a) 0 - max (f x - b) 0) - c * (max (a - f x) 0 - max (b - f x) 0) := by
        ring
      rw [e3]
      calc |(max (f x - a) 0 - max (f x - b) 0) - c * (max (a - f x) 0 - max (b - f x) 0)|
          ≤ |max (f x - a) 0 - max (f x - b) 0| + |c * (max (a - f x) 0 - max (b - f x) 0)| :=
            abs_sub _ _
        _ = |max (f x - a) 0 - max (f x - b) 0| + c * |max (a - f x) 0 - max (b - f x) 0| := by
            rw [abs_mul, abs_of_pos hc]
        _ ≤ |a - b| + c * |a - b| := by gcongr
        _ = (1 + c) * |a - b| := by ring)
  have hu : μ.real univ = 1 := by simp
  rw [hu, mul_one, Real.norm_eq_abs] at h
  exact h

lemma maxsub (y : ℝ) : max y 0 - max (-y) 0 = y := by
  rcases le_total 0 y with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [max_eq_right h, max_eq_left (by linarith)]
    ring

lemma anti {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ) (hf : Integrable f μ) (c : ℝ) (hc : 0 < c) (a b : ℝ) (hab : a < b) :
    min 1 c * (b - a) ≤ balance μ f c a - balance μ f c b := by
  unfold balance
  rw [← integral_sub (g_int μ f hf c a) (g_int μ f hf c b)]
  have hi := integral_mono (μ := μ) (integrable_const (min 1 c * (b - a)))
    ((g_int μ f hf c a).sub (g_int μ f hf c b)) (fun x => by
      show min 1 c * (b - a) ≤ (max (f x - a) 0 - c * max (a - f x) 0) -
        (max (f x - b) 0 - c * max (b - f x) 0)
      have hP : 0 ≤ max (f x - a) 0 - max (f x - b) 0 := by
        have := max_le_max (show f x - b ≤ f x - a by linarith) (le_refl (0 : ℝ))
        linarith
      have hQ : 0 ≤ max (b - f x) 0 - max (a - f x) 0 := by
        have := max_le_max (show a - f x ≤ b - f x by linarith) (le_refl (0 : ℝ))
        linarith
      have m1 := maxsub (f x - a)
      have m2 := maxsub (f x - b)
      rw [neg_sub] at m1 m2
      have hm1 : min 1 c ≤ 1 := min_le_left 1 c
      have hm2 : min 1 c ≤ c := min_le_right 1 c
      have p1 := mul_nonneg (sub_nonneg.2 hm1) hP
      have p2 := mul_nonneg (sub_nonneg.2 hm2) hQ
      nlinarith)
  rw [integral_const] at hi
  simpa using hi

lemma wint {X : Type} [MeasurableSpace X] (μ : Measure X) (c : ℝ) (s : Set X)
    (hs : MeasurableSet s) (h : X → ℝ) (hh : Integrable h μ) :
    Integrable (fun x => weight c s x * h x) μ := by
  have e : (fun x => weight c s x * h x) =
      fun x => s.indicator (fun x => c * h x) x + sᶜ.indicator h x := by
    funext x
    by_cases hx : x ∈ s <;> simp [weight, hx]
  rw [e]
  exact ((hh.const_mul c).indicator hs).add (hh.indicator hs.compl)

lemma wpos {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (c : ℝ) (hc : 0 < c) (s : Set X) (hs : MeasurableSet s) :
    0 < ∫ x, weight c s x ∂μ := by
  have hw : Integrable (fun x => weight c s x) μ := by
    have := wint μ c s hs (fun _ => 1) (integrable_const 1)
    simpa using this
  have hi := integral_mono (μ := μ) (integrable_const (min 1 c)) hw (fun x => by
    show min 1 c ≤ weight c s x
    by_cases hx : x ∈ s <;> simp [weight, hx])
  rw [integral_const, probReal_univ, one_smul] at hi
  have : 0 < min 1 c := lt_min one_pos hc
  linarith

lemma wmean {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ) (hf : Integrable f μ) (c : ℝ) (s : Set X) (hs : MeasurableSet s) (a : ℝ) :
    ∫ x, weight c s x * (f x - a) ∂μ =
      (∫ x, weight c s x * f x ∂μ) - a * ∫ x, weight c s x ∂μ := by
  have hw : Integrable (fun x => weight c s x) μ := by
    have := wint μ c s hs (fun _ => 1) (integrable_const 1)
    simpa using this
  have e : (fun x => weight c s x * (f x - a)) =
      fun x => weight c s x * f x - a * weight c s x := by
    funext x
    ring
  rw [e, integral_sub (wint μ c s hs f hf) (hw.const_mul a), integral_const_mul]

end OMA.P_mo_72473

open OMA.P_mo_72473 in
theorem OMA.solution : type_of% @OMA.S_mo_72473.main := by
  intro X _ μ _ f c hfm hf hc
  have hcont : Continuous (balance μ f c) := by
    rw [Metric.continuous_iff]
    intro b ε hε
    refine ⟨ε / (1 + c), by positivity, fun a ha => ?_⟩
    rw [Real.dist_eq] at ha ⊢
    calc |balance μ f c a - balance μ f c b| ≤ (1 + c) * |a - b| := lip μ f hf c hc a b
      _ < (1 + c) * (ε / (1 + c)) := by gcongr
      _ = ε := by field_simp
  have hanti : ∀ a b, a < b → balance μ f c b < balance μ f c a := by
    intro a b hab
    have := anti μ f hf c hc a b hab
    have : 0 < min 1 c * (b - a) := mul_pos (lt_min one_pos hc) (by linarith)
    linarith
  -- existence via the intermediate value theorem
  have hfm' : -(∫ x, |f x| ∂μ) ≤ ∫ x, f x ∂μ ∧ ∫ x, f x ∂μ ≤ ∫ x, |f x| ∂μ := by
    have := abs_integral_le_integral_abs (μ := μ) (f := f)
    have h1 := neg_abs_le (∫ x, f x ∂μ)
    have h2 := le_abs_self (∫ x, f x ∂μ)
    constructor <;> linarith
  set m := ∫ x, |f x| ∂μ with hm
  have hm0 : 0 ≤ m := integral_nonneg fun x => abs_nonneg _
  set A := (1 + c) * m + (1 + c) * m / c with hA
  have hA0 : 0 ≤ A := by positivity
  have hA1 : (1 + c) * m ≤ A := le_add_of_nonneg_right (by positivity)
  have hA2 : (1 + c) * m ≤ c * A := by
    have : c * ((1 + c) * m / c) = (1 + c) * m := by field_simp
    have hcA : c * A = c * ((1 + c) * m) + (1 + c) * m := by rw [hA, mul_add, this]
    have hpos : 0 ≤ c * ((1 + c) * m) :=
      mul_nonneg hc.le (mul_nonneg (by linarith) hm0)
    linarith
  have hlow : 0 ≤ balance μ f c (-A) := by
    unfold balance
    have hi := integral_mono (μ := μ) (f := fun x => f x + A - c * |f x|)
      (g := fun x => max (f x - -A) 0 - c * max (-A - f x) 0)
      ((hf.add (integrable_const A)).sub (hf.abs.const_mul c))
      (g_int μ f hf c (-A)) (fun x => by
        show f x + A - c * |f x| ≤ max (f x - -A) 0 - c * max (-A - f x) 0
        have h1 : f x + A ≤ max (f x - -A) 0 := by
          have := le_max_left (f x - -A) 0
          linarith
        have h2 : max (-A - f x) 0 ≤ |f x| :=
          max_le (by linarith [neg_abs_le (f x)]) (abs_nonneg _)
        nlinarith)
    have e1 := integral_sub (μ := μ) (f := fun x => f x + A) (g := fun x => c * |f x|)
      (hf.add (integrable_const A)) (hf.abs.const_mul c)
    have e2 := integral_add (μ := μ) (f := fun x => f x) (g := fun _ => A) hf (integrable_const A)
    have e3 := integral_const_mul (μ := μ) c (fun x => |f x|)
    have e4 : ∫ _ : X, A ∂μ = A := by rw [integral_const, probReal_univ, one_smul]
    rw [e1, e2, e3, e4] at hi
    rw [← hm] at hi
    nlinarith
  have hhigh : balance μ f c A ≤ 0 := by
    unfold balance
    have hi := integral_mono (μ := μ) (f := fun x => max (f x - A) 0 - c * max (A - f x) 0)
      (g := fun x => |f x| - c * (A - f x)) (g_int μ f hf c A)
      (hf.abs.sub (((integrable_const A).sub hf).const_mul c)) (fun x => by
        show max (f x - A) 0 - c * max (A - f x) 0 ≤ |f x| - c * (A - f x)
        have h1 : max (f x - A) 0 ≤ |f x| :=
          max_le (by linarith [le_abs_self (f x)]) (abs_nonneg _)
        have h2 : A - f x ≤ max (A - f x) 0 := le_max_left _ _
        nlinarith)
    have e1 := integral_sub (μ := μ) (f := fun x => |f x|) (g := fun x => c * (A - f x))
      hf.abs (((integrable_const A).sub hf).const_mul c)
    have e2 := integral_const_mul (μ := μ) c (fun x => A - f x)
    have e3 := integral_sub (μ := μ) (f := fun _ => A) (g := fun x => f x) (integrable_const A) hf
    have e4 : ∫ _ : X, A ∂μ = A := by rw [integral_const, probReal_univ, one_smul]
    rw [e1, e2, e3, e4] at hi
    rw [← hm] at hi
    nlinarith
  have hex : ∃ a, balance μ f c a = 0 := by
    have hle : -A ≤ A := by linarith
    obtain ⟨a, -, ha⟩ := intermediate_value_Icc' hle hcont.continuousOn ⟨hhigh, hlow⟩
    exact ⟨a, ha⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨a, ha⟩ := hex
    refine ⟨a, ha, fun b hb => ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hanti b a h
      linarith
    · have := hanti a b h
      linarith
  · intro a ha
    have hs0 : MeasurableSet {x | f x < a} := measurableSet_lt hfm measurable_const
    have heq : ∫ x, weight c {x | f x < a} x * (f x - a) ∂μ = 0 := by
      rw [← ha]
      unfold balance
      congr 1
      funext x
      by_cases hx : f x < a
      · have hx' : x ∈ {x | f x < a} := hx
        simp only [weight, hx', if_true]
        rw [max_eq_right (by linarith), max_eq_left (by linarith)]
        ring
      · have hx' : x ∉ {x | f x < a} := hx
        simp only [weight, hx', if_false]
        push_neg at hx
        rw [max_eq_left (by linarith), max_eq_right (by linarith)]
        ring
    have hattain : weightedMean μ f c {x | f x < a} = a := by
      unfold weightedMean
      have hp := wpos μ c hc {x | f x < a} hs0
      rw [wmean μ f hf c _ hs0 a] at heq
      field_simp
      linarith
    have hbound : ∀ s, MeasurableSet s → (∀ x, max (f x - a) 0 - c * max (a - f x) 0 ≤
        weight c s x * (f x - a)) → a ≤ weightedMean μ f c s := by
      intro s hs hpw
      have hp := wpos μ c hc s hs
      have hi := integral_mono (μ := μ) (g_int μ f hf c a)
        (wint μ c s hs (fun x => f x - a) (hf.sub (integrable_const a))) hpw
      rw [wmean μ f hf c s hs a] at hi
      unfold weightedMean
      rw [le_div_iff₀ hp]
      unfold balance at ha
      linarith
    have hbound' : ∀ s, MeasurableSet s → (∀ x, weight c s x * (f x - a) ≤
        max (f x - a) 0 - c * max (a - f x) 0) → weightedMean μ f c s ≤ a := by
      intro s hs hpw
      have hp := wpos μ c hc s hs
      have hi := integral_mono (μ := μ)
        (wint μ c s hs (fun x => f x - a) (hf.sub (integrable_const a))) (g_int μ f hf c a) hpw
      rw [wmean μ f hf c s hs a] at hi
      unfold weightedMean
      rw [div_le_iff₀ hp]
      unfold balance at ha
      linarith
    refine ⟨fun hc1 => ⟨⟨{x | f x < a}, hs0, hattain⟩, ?_⟩,
      fun hc1 => ⟨⟨{x | f x < a}, hs0, hattain⟩, ?_⟩⟩
    · rintro v ⟨s, hs, rfl⟩
      apply hbound s hs
      intro x
      rcases le_total a (f x) with h | h
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
        by_cases hx : x ∈ s <;> simp only [weight, hx, if_true, if_false] <;> nlinarith
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
        by_cases hx : x ∈ s <;> simp only [weight, hx, if_true, if_false] <;> nlinarith
    · rintro v ⟨s, hs, rfl⟩
      apply hbound' s hs
      intro x
      rcases le_total a (f x) with h | h
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
        by_cases hx : x ∈ s <;> simp only [weight, hx, if_true, if_false] <;> nlinarith
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
        by_cases hx : x ∈ s <;> simp only [weight, hx, if_true, if_false] <;> nlinarith
