import OMAStatements.S_mo_364814
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_364814.main := by
  intro c p
  refine ⟨p.natDegree + 1, ?_⟩
  have h : ∀ k : ℕ, (fun x : Polynomial (Polynomial ℂ) => Polynomial.C c * Polynomial.derivative x)^[k] p
      = Polynomial.C c ^ k * Polynomial.derivative^[k] p := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', ← Polynomial.C_pow,
        Polynomial.derivative_C_mul, Polynomial.C_pow]
      ring
  rw [h, Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self _), mul_zero]
