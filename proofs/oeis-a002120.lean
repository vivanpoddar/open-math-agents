import OMAStatements.S_oeis_a002120
import Mathlib

namespace OMA002120Aux

def seq (n : ℕ) : ℤ :=
  if h0 : n = 0 then 0 else if h1 : n = 1 then 0 else if h2 : n = 2 then -2 else
    (if Nat.Prime n then (-1 : ℤ) ^ (n + 1) * n else 0) - seq (n - 2) +
      ∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q),
        (if hq : 3 ≤ q then seq (n - q) else 0)
termination_by n
decreasing_by all_goals omega

theorem seq_rec (n : ℕ) (hn : 2 < n) :
    seq n = (if Nat.Prime n then (-1 : ℤ) ^ (n + 1) * n else 0) - seq (n - 2) +
      ∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q), seq (n - q) := by
  rw [seq, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
  congr 1
  apply Finset.sum_congr rfl
  intro q hq
  rw [dif_pos (Finset.mem_filter.1 hq).2.2]

end OMA002120Aux

open OMA.S_oeis_a002120 OMA002120Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a002120.main := by
  refine ⟨seq, ⟨by rw [seq]; simp, by rw [seq]; simp, by rw [seq]; simp, fun n hn => ?_⟩, ?_⟩
  · rw [seq_rec n hn]; ring
  · rintro b ⟨h0, h1, h2, hrec⟩
    funext n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ 2 < n by omega) with rfl | rfl | rfl | hn
      · rw [h0, seq]; simp
      · rw [h1, seq]; simp
      · rw [h2, seq]; simp
      · have hb := hrec n hn
        have hsum : ∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q), b (n - q) =
            ∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q), seq (n - q) := by
          apply Finset.sum_congr rfl
          intro q hq
          have := (Finset.mem_filter.1 hq).2.2
          exact ih _ (by omega)
        rw [seq_rec n hn, ← hsum, ← ih (n - 2) (by omega)]
        linarith
