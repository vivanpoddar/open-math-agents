import OMAStatements.S_arxiv_2012_15653
import Mathlib

open Finset OMA.S_arxiv_2012_15653 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2012_15653.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    rw [sum_bernoulli, if_neg (by omega)]
  · intro n hn
    calc ∑ k ∈ range (n + 1), (n.choose k : ℚ) * bernoulli k / ((n : ℚ) + 1 - k)
        = ∑ k ∈ range (n + 1), ((n + 1).choose k : ℚ) * bernoulli k / ((n : ℚ) + 1) := by
          refine sum_congr rfl (fun k hk => ?_)
          have hk' : k ≤ n := by simp at hk; omega
          have hkq : (k : ℚ) ≤ n := by exact_mod_cast hk'
          have hpos : (0 : ℚ) < (n : ℚ) + 1 - k := by linarith
          have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_succ_eq n k)
          push_cast [Nat.cast_sub (show k ≤ n + 1 by omega)] at h
          rw [div_eq_div_iff hpos.ne' (by positivity)]
          linear_combination (bernoulli k : ℚ) * h
      _ = 0 := by
          rw [← Finset.sum_div, sum_bernoulli, if_neg (by omega), zero_div]
  · intro n hn
    have key : ∑ j ∈ range (n + 1), ((n + 2).choose j : ℚ) * bernoulli j =
        -((n : ℚ) + 2) * bernoulli (n + 1) := by
      have h := sum_bernoulli (n + 2)
      rw [if_neg (by omega), show n + 2 = (n + 1) + 1 from rfl, Finset.sum_range_succ,
        Nat.choose_succ_self_right] at h
      push_cast at h
      linarith
    let g : ℕ → ℚ := fun j => ((n + 2).choose j : ℚ) * bernoulli j / ((n + 2).factorial : ℚ)
    have hrefl := Finset.sum_range_reflect g (n + 1)
    calc ∑ k ∈ range (n + 1), bernoulli (n - k) / (((n - k).factorial : ℚ) * (k + 2).factorial)
        = ∑ k ∈ range (n + 1), g (n + 1 - 1 - k) := by
          refine sum_congr rfl (fun k hk => ?_)
          have hk' : k ≤ n := by simp at hk; omega
          simp only [g]
          rw [show n + 1 - 1 - k = n - k by omega]
          have hc := Nat.choose_mul_factorial_mul_factorial (show n - k ≤ n + 2 by omega)
          rw [show n + 2 - (n - k) = k + 2 by omega] at hc
          rw [← hc]
          push_cast
          have h1 : ((n - k).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
          have h2 : ((k + 2).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
          have h3 : ((n + 2).choose (n - k) : ℚ) ≠ 0 := by
            exact_mod_cast (Nat.choose_pos (by omega)).ne'
          field_simp
      _ = ∑ j ∈ range (n + 1), g j := hrefl
      _ = (-((n : ℚ) + 2) * bernoulli (n + 1)) / ((n + 2).factorial : ℚ) := by
          simp only [g]
          rw [← Finset.sum_div, key]
      _ = - bernoulli (n + 1) / ((n + 1).factorial : ℚ) := by
          rw [show n + 2 = (n + 1) + 1 from rfl, Nat.factorial_succ (n + 1)]
          push_cast
          have h1 : ((n + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
          have h2 : (n : ℚ) + 1 + 1 ≠ 0 := by positivity
          field_simp
          ring
  · intro n hodd hn1
    exact bernoulli_eq_zero_of_odd hodd (by have := hodd.pos; omega)
  · intro n hn
    have hn0 : n ≠ 0 := by omega
    rw [riemannZeta_two_mul_nat hn0]
    have h2 : (2 : ℂ) ^ (2 * n) = 2 * 2 ^ (2 * n - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hs : (-1 : ℂ) ^ (n + 1) * (-1) ^ (n + 1) = 1 := by
      rw [← mul_pow]; simp
    have hF : ((2 * n).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hP : (2 : ℂ) ^ (2 * n - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [mul_pow, h2]
    calc (bernoulli (2 * n) : ℂ) = ((-1 : ℂ) ^ (n + 1) * (-1) ^ (n + 1)) * bernoulli (2 * n) := by
          rw [hs, one_mul]
      _ = _ := by
          field_simp
