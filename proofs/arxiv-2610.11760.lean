import OMAStatements.S_arxiv_2610_11760
import Mathlib

open Finset OMA.S_arxiv_2610_11760 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_11760.main := by
  intro m hm A B MA MB δ hMA hMB hA hB hδ
  constructor
  · have expand : ∏ ℓ, (A ℓ + δ * B ℓ) = ∑ k ∈ range (m + 1),
        ∑ S ∈ (univ : Finset (Fin m)).powersetCard k, δ ^ k * (∏ j ∈ S, B j) * ∏ ℓ ∈ Sᶜ, A ℓ := by
      rw [show (∏ ℓ, (A ℓ + δ * B ℓ)) = ∏ ℓ, (δ * B ℓ + A ℓ) from
        Finset.prod_congr rfl (fun _ _ => add_comm _ _)]
      rw [Finset.prod_add, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
        (t := range (m + 1)) (fun S _ => by
          rw [mem_range]; have := Finset.card_le_univ S; rw [Fintype.card_fin] at this; omega)]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← Finset.powersetCard_eq_filter]
      refine Finset.sum_congr rfl (fun S hS => ?_)
      rw [Finset.mem_powersetCard] at hS
      rw [Finset.prod_mul_distrib, Finset.prod_const, hS.2, Finset.compl_eq_univ_sdiff]
    have hsplit : ∀ F : ℕ → ℝ, ∑ k ∈ range (m + 1), F k = F 0 + F 1 + ∑ k ∈ Icc 2 m, F k := by
      intro F
      have hr : range (m + 1) = ({0, 1} : Finset ℕ) ∪ Icc 2 m := by
        ext k; simp only [mem_range, mem_union, mem_insert, mem_singleton, mem_Icc]; omega
      have hd : Disjoint ({0, 1} : Finset ℕ) (Icc 2 m) := by
        rw [Finset.disjoint_left]
        intro k hk hk'
        simp only [mem_insert, mem_singleton] at hk
        rw [mem_Icc] at hk'
        omega
      rw [hr, Finset.sum_union hd, Finset.sum_pair (by norm_num)]
    have h := hsplit (fun k => ∑ S ∈ (univ : Finset (Fin m)).powersetCard k,
        δ ^ k * (∏ j ∈ S, B j) * ∏ ℓ ∈ Sᶜ, A ℓ)
    rw [expand, h]
    have h0 : ∑ S ∈ (univ : Finset (Fin m)).powersetCard 0,
        δ ^ 0 * (∏ j ∈ S, B j) * ∏ ℓ ∈ Sᶜ, A ℓ = ∏ ℓ, A ℓ := by
      simp [Finset.powersetCard_zero]
    have h1 : ∑ S ∈ (univ : Finset (Fin m)).powersetCard 1,
        δ ^ 1 * (∏ j ∈ S, B j) * ∏ ℓ ∈ Sᶜ, A ℓ =
          δ * ∑ r, B r * ∏ ℓ ∈ Finset.univ.erase r, A ℓ := by
      rw [Finset.powersetCard_one, Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      simp only [Function.Embedding.coeFn_mk, Finset.prod_singleton, Finset.compl_singleton]
      ring
    have h2 : ∑ k ∈ Icc 2 m, ∑ S ∈ (univ : Finset (Fin m)).powersetCard k,
        δ ^ k * (∏ j ∈ S, B j) * ∏ ℓ ∈ Sᶜ, A ℓ = remainder m A B δ := by
      unfold remainder
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [Finset.mem_Icc] at hk
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun S _ => ?_)
      have : δ ^ k = δ ^ 2 * δ ^ (k - 2) := by
        rw [← pow_add]; congr 1; omega
      rw [this]
      ring
    rw [h0, h1, h2]
  · unfold remainder
    rw [abs_mul, abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg δ)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hc : ((univ : Finset (Fin m)).powersetCard k).card = m.choose k := by
      simp [Finset.card_powersetCard]
    calc ∑ S ∈ (univ : Finset (Fin m)).powersetCard k,
          |δ ^ (k - 2) * (∏ j ∈ S, B j) * ∏ ℓ ∈ Sᶜ, A ℓ|
        ≤ ∑ S ∈ (univ : Finset (Fin m)).powersetCard k, MB ^ k * MA ^ (m - k) := by
          refine Finset.sum_le_sum fun S hS => ?_
          have hSc := (Finset.mem_powersetCard.mp hS).2
          rw [abs_mul, abs_mul, abs_pow, Finset.abs_prod, Finset.abs_prod]
          have e1 : |δ| ^ (k - 2) ≤ 1 := pow_le_one₀ (abs_nonneg _) hδ
          have e2 : ∏ j ∈ S, |B j| ≤ MB ^ k := by
            rw [← hSc]
            calc ∏ j ∈ S, |B j| ≤ ∏ j ∈ S, MB :=
                  Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => hB j)
              _ = MB ^ S.card := Finset.prod_const _
          have e3 : ∏ ℓ ∈ Sᶜ, |A ℓ| ≤ MA ^ (m - k) := by
            have hcc : Sᶜ.card = m - k := by
              rw [Finset.card_compl, Fintype.card_fin, hSc]
            rw [← hcc]
            calc ∏ ℓ ∈ Sᶜ, |A ℓ| ≤ ∏ ℓ ∈ Sᶜ, MA :=
                  Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => hA j)
              _ = MA ^ Sᶜ.card := Finset.prod_const _
          have n1 : 0 ≤ |δ| ^ (k - 2) := by positivity
          have n2 : 0 ≤ ∏ j ∈ S, |B j| := Finset.prod_nonneg (fun _ _ => abs_nonneg _)
          have n3 : 0 ≤ ∏ ℓ ∈ Sᶜ, |A ℓ| := Finset.prod_nonneg (fun _ _ => abs_nonneg _)
          calc (|δ| ^ (k - 2) * ∏ j ∈ S, |B j|) * ∏ ℓ ∈ Sᶜ, |A ℓ|
              ≤ 1 * MB ^ k * MA ^ (m - k) :=
                mul_le_mul (mul_le_mul e1 e2 n2 zero_le_one) e3 n3 (by positivity)
            _ = MB ^ k * MA ^ (m - k) := by ring
      _ = (m.choose k : ℝ) * MB ^ k * MA ^ (m - k) := by
          rw [Finset.sum_const, hc, nsmul_eq_mul]; ring
