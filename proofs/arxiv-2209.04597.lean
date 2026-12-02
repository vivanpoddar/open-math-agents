import OMAStatements.S_arxiv_2209_04597
import Mathlib

namespace OMA.P_arxiv_2209_04597

theorem count (m e : ℕ) (hm : 0 < m) :
    ∑ j ∈ Finset.range (m * e), (if m ∣ j then (m : ℤ) else 0) = (m : ℤ) * e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    rw [Finset.sum_eq_single 0]
    · simp only [add_zero, dvd_mul_right, if_true]
      push_cast; ring
    · intro i hi hi0
      rw [Finset.mem_range] at hi
      rw [if_neg]
      intro h
      have h2 : m ∣ i := (Nat.dvd_add_right (dvd_mul_right m e)).mp h
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) h2
      omega
    · intro h; exact absurd (Finset.mem_range.mpr hm) h

theorem coprime_dvd (t : Finset ℕ) (ht : (t : Set ℕ).Pairwise Nat.Coprime) (z : ℕ)
    (h : ∀ c ∈ t, c ∣ z) : (∏ c ∈ t, c) ∣ z := by
  have hs : (t : Set ℕ).Pairwise (Function.onFun IsCoprime fun c : ℕ => (c : ℤ)) := by
    intro a ha b hb hab
    exact Nat.isCoprime_iff_coprime.mpr (ht ha hb hab)
  have := Finset.prod_dvd_of_coprime (z := (z : ℤ)) hs
    (fun c hc => Int.natCast_dvd_natCast.mpr (h c hc))
  rw [← Nat.cast_prod] at this
  exact Int.natCast_dvd_natCast.mp this

theorem prodh (t : Finset ℕ) (ht : (t : Set ℕ).Pairwise Nat.Coprime) (j : ℕ) :
    ∏ c ∈ t, (if c ∣ j then (c : ℤ) else 0) =
      if (∏ c ∈ t, c) ∣ j then ((∏ c ∈ t, c : ℕ) : ℤ) else 0 := by
  by_cases h : ∀ c ∈ t, c ∣ j
  · rw [Finset.prod_congr rfl (fun c hc => if_pos (h c hc)), if_pos (coprime_dvd t ht j h)]
    push_cast; rfl
  · rw [not_forall] at h
    simp only [not_forall] at h
    obtain ⟨c, hc, hcj⟩ := h
    rw [Finset.prod_eq_zero hc (if_neg hcj), if_neg]
    intro hd
    exact hcj ((Finset.dvd_prod_of_mem _ hc).trans hd)

end OMA.P_arxiv_2209_04597

open OMA.P_arxiv_2209_04597 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2209_04597.main := by
  intro C d hne hpos hC hd0 hdiv
  have hsplit : ∀ j : ℕ, ∏ c ∈ C, (if c ∣ j then (c : ℤ) - 1 else -1) =
      ∏ c ∈ C, ((if c ∣ j then (c : ℤ) else 0) + (-1)) := fun j =>
    Finset.prod_congr rfl (fun c _ => by split_ifs <;> ring)
  simp_rw [hsplit, Finset.prod_add]
  rw [Finset.sum_comm]
  have inner : ∀ t ∈ C.powerset,
      ∑ j ∈ Finset.range d, (∏ c ∈ t, (if c ∣ j then (c : ℤ) else 0)) * ∏ c ∈ C \ t, (-1 : ℤ) =
        (d : ℤ) * ∏ c ∈ C \ t, (-1 : ℤ) := by
    intro t ht
    rw [← Finset.sum_mul]
    congr 1
    rw [Finset.mem_powerset] at ht
    have htC : (t : Set ℕ).Pairwise Nat.Coprime := hC.mono (by exact_mod_cast ht)
    simp_rw [prodh t htC]
    have hm : 0 < ∏ c ∈ t, c := Finset.prod_pos (fun c hc => hpos c (ht hc))
    obtain ⟨e, he⟩ := coprime_dvd t htC d (fun c hc => hdiv c (ht hc))
    rw [he, count _ e hm]
    push_cast; ring
  rw [Finset.sum_congr rfl inner, ← Finset.mul_sum]
  have hz : ∑ t ∈ C.powerset, ∏ c ∈ C \ t, (-1 : ℤ) = 0 := by
    have h := (Finset.prod_add (fun _ => (1 : ℤ)) (fun _ => (-1 : ℤ)) C).symm
    simp only [Finset.prod_const_one, one_mul] at h
    rw [h]
    obtain ⟨c, hc⟩ := hne
    exact Finset.prod_eq_zero hc (by norm_num)
  rw [hz, mul_zero]
