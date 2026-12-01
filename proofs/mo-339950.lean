import OMAStatements.S_mo_339950
import Mathlib

namespace MO339950Aux
open OMA.S_mo_339950

theorem sas_iff (D : Type*) [DivisionRing D] :
    SumsAreSquares D ↔ ∀ u v : D, ∃ w : D, u ^ 2 + v ^ 2 = w ^ 2 := by
  constructor
  · intro h u v
    obtain ⟨z, hz⟩ := h [u, v]
    exact ⟨z, by simpa using hz⟩
  · intro h l
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons x l ih =>
      obtain ⟨z, hz⟩ := ih
      obtain ⟨w, hw⟩ := h x z
      exact ⟨w, by rw [List.map_cons, List.sum_cons, hz, hw]⟩

end MO339950Aux

theorem OMA.solution : type_of% @OMA.S_mo_339950.main := by
  refine ⟨fun K _ => ?_, fun D _ => ?_⟩
  · rw [MO339950Aux.sas_iff]
    constructor
    · intro h x
      obtain ⟨w, hw⟩ := h 1 x
      exact ⟨w, by simpa using hw⟩
    · intro h u v
      by_cases hu : u = 0
      · exact ⟨v, by simp [hu]⟩
      · obtain ⟨y, hy⟩ := h (v / u)
        refine ⟨u * y, ?_⟩
        rw [mul_pow, ← hy]
        field_simp
  · rw [MO339950Aux.sas_iff]
    constructor
    · intro h a ha x
      obtain ⟨w, hw0⟩ := h a (x * a)
      refine ⟨w * a⁻¹, ?_⟩
      have hw' : w * w = a * a + x * a * (x * a) := by
        simp only [sq] at hw0
        exact hw0.symm
      calc a + x * a * x = (a * a + x * a * (x * a)) * a⁻¹ := by simp [mul_assoc, add_mul, ha]
        _ = w * w * a⁻¹ := by rw [hw']
        _ = w * a⁻¹ * a * (w * a⁻¹) := by simp [mul_assoc, ha]
    · intro h u v
      by_cases hu : u = 0
      · exact ⟨v, by simp [hu]⟩
      · obtain ⟨y, hy⟩ := h u hu (v * u⁻¹)
        refine ⟨y * u, ?_⟩
        have e : y * u * y = u + v * v * u⁻¹ := by
          rw [← hy]
          simp [mul_assoc, hu]
        calc u ^ 2 + v ^ 2 = (u + v * v * u⁻¹) * u := by simp [sq, add_mul, mul_assoc, hu]
          _ = y * u * y * u := by rw [e]
          _ = (y * u) ^ 2 := by simp [sq, mul_assoc]
