import OMAStatements.S_oeis_a191997
import Mathlib

namespace OMATwinAux

open Filter Topology

noncomputable def term (p : ℕ) : ℝ := if p = 2 then 1 else 1 - (1 / ((p : ℝ) - 1)) ^ 2

noncomputable def f (p : Nat.Primes) : ℝ := term (p : ℕ) - 1

theorem bound (p : Nat.Primes) : ‖f p‖ ≤ 4 / ((p : ℕ) : ℝ) ^ 2 := by
  have hp2 : 2 ≤ (p : ℕ) := p.2.two_le
  have hpr : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast hp2
  unfold f term
  split_ifs with h
  · simp only [sub_self, norm_zero]; positivity
  · rw [show (1 - (1 / (((p : ℕ) : ℝ) - 1)) ^ 2 - 1) = -(1 / (((p : ℕ) : ℝ) - 1)) ^ 2 by ring,
      norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : (0 : ℝ) < ((p : ℕ) : ℝ) - 1 := by linarith
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

theorem summ : Summable f := by
  have hs : Summable (fun n : ℕ => 4 / (n : ℝ) ^ 2) := by
    have := (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2)).mul_left 4
    simpa [div_eq_mul_inv] using this
  have hs' : Summable (fun p : Nat.Primes => 4 / ((p : ℕ) : ℝ) ^ 2) :=
    hs.comp_injective (fun a b h => Subtype.ext h)
  exact hs'.of_norm_bounded bound

theorem termpos (p : Nat.Primes) : 0 < 1 + f p := by
  have hp2 : 2 ≤ (p : ℕ) := p.2.two_le
  have hpr : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast hp2
  unfold f term
  split_ifs with h
  · norm_num
  · have h3 : (3 : ℝ) ≤ ((p : ℕ) : ℝ) := by
      have : 3 ≤ (p : ℕ) := by omega
      exact_mod_cast this
    have h1 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) - 1 := by linarith
    have : (1 / (((p : ℕ) : ℝ) - 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h0 : 0 ≤ (1 / (((p : ℕ) : ℝ) - 1)) := by positivity
    nlinarith

theorem hasProd_pos : ∃ T : ℝ, 0 < T ∧ HasProd (fun p : Nat.Primes => term (p : ℕ)) T := by
  obtain ⟨a, ha⟩ := Real.summable_log_one_add_of_summable summ
  refine ⟨Real.exp a, Real.exp_pos a, ?_⟩
  have := Real.hasProd_of_hasSum_log termpos ha
  simpa [f] using this

theorem nth_inj : Function.Injective (Nat.nth Nat.Prime) :=
  Nat.nth_injective Nat.infinite_setOfPred_prime

noncomputable def e : ℕ ≃ Nat.Primes :=
  Equiv.ofBijective (fun k => ⟨Nat.nth Nat.Prime k, Nat.prime_nth_prime k⟩)
    ⟨fun _ _ h => nth_inj (congrArg Subtype.val h), fun p =>
      ⟨Nat.count Nat.Prime p, Subtype.ext (Nat.nth_count p.2)⟩⟩

theorem nth_ne_two (k : ℕ) : Nat.nth Nat.Prime (k + 1) ≠ 2 := by
  intro h
  have := nth_inj (h.trans Nat.nth_prime_zero_eq_two.symm)
  omega

theorem pp_eq (n : ℕ) : OMA.S_oeis_a191997.partialProduct (n + 1) =
    2 * ∏ i ∈ Finset.range (n + 1), term (Nat.nth Nat.Prime i) := by
  induction n with
  | zero =>
    simp [OMA.S_oeis_a191997.partialProduct, term, Nat.nth_prime_zero_eq_two]
  | succ n ih =>
    unfold OMA.S_oeis_a191997.partialProduct at ih ⊢
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.prod_insert (by simp),
      Finset.prod_range_succ]
    have hdiv : (2 : ℝ) * ∏ j ∈ Finset.Icc 2 (n + 1),
        (1 - (1 / ((OMA.S_oeis_a191997.prime j : ℝ) - 1)) ^ 2) =
        2 * ∏ i ∈ Finset.range (n + 1), term (Nat.nth Nat.Prime i) := ih
    have hlast : (1 - (1 / ((OMA.S_oeis_a191997.prime (n + 1 + 1) : ℝ) - 1)) ^ 2) =
        term (Nat.nth Nat.Prime (n + 1)) := by
      unfold term OMA.S_oeis_a191997.prime
      rw [if_neg (nth_ne_two n)]
      rfl
    rw [hlast, mul_left_comm, hdiv]
    ring

end OMATwinAux

open OMATwinAux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a191997.main) := by
  intro h
  obtain ⟨T, hT, hP⟩ := hasProd_pos
  have hT' : OMA.S_oeis_a191997.twinPrimeConstant = T := hP.tprod_eq
  have hN : HasProd (fun k : ℕ => term (Nat.nth Nat.Prime k)) T :=
    (e.hasProd_iff (f := fun p : Nat.Primes => term (p : ℕ))).2 hP
  have h1 : Filter.Tendsto (fun n => OMA.S_oeis_a191997.partialProduct (n + 1))
      Filter.atTop (nhds (2 * T)) := by
    have := (hN.tendsto_prod_nat.comp (Filter.tendsto_add_atTop_nat 1)).const_mul 2
    refine this.congr (fun n => ?_)
    simp [Function.comp, pp_eq]
  have h2 : Filter.Tendsto (fun n => OMA.S_oeis_a191997.partialProduct (n + 1))
      Filter.atTop (nhds T) := by
    rw [← hT']; exact h.comp (Filter.tendsto_add_atTop_nat 1)
  have := tendsto_nhds_unique h1 h2
  linarith
