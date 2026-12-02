import OMAStatements.S_mse_122690
import Mathlib

open OMA.S_mse_122690 in
theorem OMA.solution : type_of% @OMA.S_mse_122690.main := by
  intro L M P Q A B a1 a0 b1 b0 x answer
  classical
  have wA : ∃ u : Bits, u.length ≤ P.eval x.length ∧ A (decide (L x)) x u = true := by
    by_cases hL : L x
    · simpa [hL] using (a1 x).mp hL
    · simpa [hL] using (a0 x).mp hL
  have wB : ∃ v : Bits, v.length ≤ Q.eval x.length ∧ B (decide (M x)) x v = true := by
    by_cases hM : M x
    · simpa [hM] using (b1 x).mp hM
    · simpa [hM] using (b0 x).mp hM
  have backA : ∀ (a : Bool) (u : Bits), A a x u = true → u.length ≤ P.eval x.length →
      (a = true ↔ L x) := by
    intro a u h hl
    cases a
    · simp only [Bool.false_eq_true, false_iff]; exact (a0 x).mpr ⟨u, hl, h⟩
    · simp only [true_iff]; exact (a1 x).mpr ⟨u, hl, h⟩
  have backB : ∀ (b : Bool) (v : Bits), B b x v = true → v.length ≤ Q.eval x.length →
      (b = true ↔ M x) := by
    intro b v h hl
    cases b
    · simp only [Bool.false_eq_true, false_iff]; exact (b0 x).mpr ⟨v, hl, h⟩
    · simp only [true_iff]; exact (b1 x).mpr ⟨v, hl, h⟩
  constructor
  · intro h
    obtain ⟨u, hu, hAu⟩ := wA
    obtain ⟨v, hv, hBv⟩ := wB
    refine ⟨u, v, decide (L x), decide (M x), hu, hv, ?_, ?_⟩
    · simp only [Polynomial.eval_add, Polynomial.eval_C]
      omega
    · simp only [combine, hAu, hBv, Bool.and_true]
      cases answer <;> by_cases hL : L x <;> by_cases hM : M x <;> simp_all
  · rintro ⟨u, v, a, b, hu, hv, _, hc⟩
    simp only [combine, Bool.and_eq_true] at hc
    obtain ⟨⟨hab, hAu⟩, hBv⟩ := hc
    have ha := backA a u hAu hu
    have hb := backB b v hBv hv
    cases answer <;> cases a <;> cases b <;> simp_all
