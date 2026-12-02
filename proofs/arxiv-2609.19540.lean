import OMAStatements.S_arxiv_2609_19540
import Mathlib

open OMA.S_arxiv_2609_19540 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_19540.main := by
  intro A _ ρ payoff C hC hρ hsum hpay n
  induction n with
  | zero => intro path; exact hpay path
  | succ n ih =>
    intro path
    simp only [pathTotal]
    constructor
    · exact Finset.sum_nonneg (fun i _ => mul_nonneg (hρ path i) (ih (path ++ [i])).1)
    · calc ∑ i : A, ρ path i * pathTotal ρ payoff n (path ++ [i])
          ≤ ∑ i : A, ρ path i * C :=
            Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ih (path ++ [i])).2 (hρ path i))
        _ = (∑ i : A, ρ path i) * C := by rw [Finset.sum_mul]
        _ ≤ 1 * C := mul_le_mul_of_nonneg_right (hsum path) hC
        _ = C := one_mul C
