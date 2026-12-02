import OMAStatements.S_arxiv_2302_09354
import Mathlib

namespace OMA.P_arxiv_2302_09354
open OMA.S_arxiv_2302_09354

theorem qint_ne (n : ℕ) (hn : 0 < n) : qint n ≠ 0 := by
  have h : qint n =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (∑ i ∈ Finset.range n, Polynomial.X ^ i) := by
    simp [qint, map_sum, map_pow, RatFunc.algebraMap_X]
  rw [h]
  refine (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ))).mpr ?_
  intro h0
  have := congrArg (Polynomial.eval 1) h0
  simp at this
  omega

theorem qfact_ne (n : ℕ) : qfact n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => qint_ne _ (by omega))

theorem tele : ∀ (n : ℕ) (j : Fin n → ℕ),
    gaussProd n j = qfact (∑ i, j i) / ∏ k, qfact (j k) := by
  intro n
  induction n with
  | zero => intro j; simp [gaussProd, qfact]
  | succ n ih =>
    intro j
    have hS : ∀ k : Fin n, (∑ i ∈ Finset.univ.filter (fun i => i ≤ Fin.castSucc k), j i) =
        ∑ i ∈ Finset.univ.filter (fun i => i ≤ k), j (Fin.castSucc i) := by
      intro k
      rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
      simp only [Fin.castSucc_le_castSucc_iff]
      rw [if_neg (not_le.mpr (Fin.castSucc_lt_last k)), add_zero]
    have hL : (∑ i ∈ Finset.univ.filter (fun i => i ≤ Fin.last n), j i) = ∑ i, j i := by
      rw [Finset.filter_true_of_mem (fun i _ => Fin.le_last i)]
    unfold gaussProd
    rw [Fin.prod_univ_castSucc]
    simp only [hS, hL]
    have := ih (fun i => j (Fin.castSucc i))
    unfold gaussProd at this
    rw [this]
    unfold gauss
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    rw [show (∑ i : Fin n, j i.castSucc) + j (Fin.last n) - j (Fin.last n) =
      ∑ i : Fin n, j i.castSucc by omega]
    have h1 := qfact_ne (∑ i : Fin n, j i.castSucc)
    have h2 : ∏ k : Fin n, qfact (j k.castSucc) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun _ _ => qfact_ne _)
    have h3 := qfact_ne (j (Fin.last n))
    field_simp

end OMA.P_arxiv_2302_09354

open OMA.S_arxiv_2302_09354 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_09354.main := by
  intro n j ω
  rw [OMA.P_arxiv_2302_09354.tele, OMA.P_arxiv_2302_09354.tele]
  simp only [Function.comp]
  rw [Equiv.sum_comp ω j, Equiv.prod_comp ω (fun k => qfact (j k))]
