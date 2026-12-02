import OMAStatements.S_arxiv_2206_00642
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_00642.main := by
  intro J hJ k
  induction k with
  | zero =>
    intro n
    refine ⟨Polynomial.C (if n = 0 then 1 else 0), fun m _ => ?_⟩
    split_ifs <;> simp [PowerSeries.coeff_one, *]
  | succ k ih =>
    intro n
    have key : ∀ s : Finset (ℕ × ℕ), ∃ Q : Polynomial ℚ, ∀ m : ℕ, 3 ≤ m →
        ∑ x ∈ s, PowerSeries.coeff x.1 (J m ^ k) * PowerSeries.coeff x.2 (J m) =
          Q.eval (m : ℚ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨0, fun m _ => by simp⟩
      | insert a s ha ihs =>
        obtain ⟨Q, hQ⟩ := ihs
        obtain ⟨P1, h1⟩ := ih a.1
        obtain ⟨P2, h2⟩ := hJ a.2
        refine ⟨P1 * P2 + Q, fun m hm => ?_⟩
        rw [Finset.sum_insert ha, hQ m hm, h1 m hm, h2 m hm, Polynomial.eval_add,
          Polynomial.eval_mul]
    obtain ⟨Q, hQ⟩ := key (Finset.HasAntidiagonal.antidiagonal n)
    refine ⟨Q, fun m hm => ?_⟩
    rw [pow_succ, PowerSeries.coeff_mul]
    exact hQ m hm
