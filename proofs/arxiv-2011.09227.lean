import OMAStatements.S_arxiv_2011_09227
import Mathlib

namespace OMA.P_arxiv_2011_09227
open OMA.S_arxiv_2011_09227

theorem sum_mul_alpha {n : ℕ} (a b : Fin n) (f : Fin n → ℝ) :
    ∑ i, f i * alpha a b i = f b - f a := by
  simp [alpha, mul_sub, Finset.sum_sub_distrib]

theorem sum_mul_beta (k : ℕ) {n : ℕ} (f : Fin n → ℝ) :
    ∑ i, f i * beta k i = ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), f i := by
  simp [beta, Finset.sum_filter]

end OMA.P_arxiv_2011_09227

open OMA.S_arxiv_2011_09227 OMA.P_arxiv_2011_09227 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2011_09227.main := by
  intro k n hn hk h2k x
  constructor
  · intro a b hab
    have hab' : a ≠ b := by
      intro h; rw [h] at hab; omega
    have hs : ∑ i, alpha a b i = 0 := by
      have := sum_mul_alpha a b (fun _ => 1); simpa using this
    have hb : alpha a b b = 1 := by simp [alpha, hab'.symm]
    have ha : alpha a b a = -1 := by simp [alpha, hab']
    have h1 : ip k (alpha a b) (alpha a b) = 2 := by
      simp only [ip, hs, sum_mul_alpha, hb, ha]; ring
    have h2 : ip k (fun j => (x j : ℝ)) (alpha a b) = x b - x a := by
      simp only [ip, hs, sum_mul_alpha]; ring
    funext j
    simp only [OMA.S_arxiv_2011_09227.refl, h1, h2]
    by_cases hjb : j = b
    · subst hjb; rw [hb, Equiv.swap_apply_right]; ring
    · by_cases hja : j = a
      · subst hja; rw [ha, Equiv.swap_apply_left]; ring
      · rw [Equiv.swap_apply_of_ne_of_ne hja hjb]
        simp [alpha, hja, hjb]
  · have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    set F := Finset.univ.filter (fun i : Fin n => i.val < k) with hF
    have hcard : (F.card : ℝ) = k := by
      rw [hF, Fin.card_filter_val_lt]; congr 1; omega
    have hsb : ∑ i, beta k (n := n) i = k := by
      have := sum_mul_beta k (n := n) (fun _ => 1)
      simp only [one_mul] at this
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    have hbb : ip k (beta k (n := n)) (beta k) = 2 := by
      simp only [ip, hsb, sum_mul_beta]
      have : ∑ i ∈ F, beta k (n := n) i = k := by
        rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ))]
        · rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
        · intro i hi; simp [hF] at hi; simp [beta, hi]
      rw [← hF, this]; field_simp; ring
    have hsplit : ∑ i, (x i : ℝ) = ∑ i ∈ F, (x i : ℝ) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), (x i : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val < k)]
      congr 1
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext i; simp
    have hvb : ip k (fun j => (x j : ℝ)) (beta k) =
        ∑ i ∈ F, (x i : ℝ) + (2 - (k : ℝ)) / (k : ℝ) ^ 2 * (∑ i, (x i : ℝ)) * k := by
      simp only [ip, hsb, sum_mul_beta]
      rfl
    funext j
    simp only [OMA.S_arxiv_2011_09227.refl, hbb, hvb]
    split_ifs with hj
    · simp only [beta, hj, if_true]
      rw [hsplit]; field_simp; ring
    · simp [beta, hj]
