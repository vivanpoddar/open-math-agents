import OMAStatements.S_arxiv_1912_07481
import Mathlib

open Matrix OMA.S_arxiv_1912_07481

namespace OMA.P_arxiv_1912_07481

theorem hAv (n : ℕ) (v : Fin n → ℝ) (i : Fin n) :
    (A n *ᵥ v) i = v (Fin.rev i) - (if h : 0 < i.val then v ⟨n - i.val, by omega⟩ else 0) := by
  simp only [mulVec, dotProduct, A]
  have hterm : ∀ j : Fin n, (if i.val + j.val + 1 = n then (1 : ℝ) else if i.val + j.val = n then -1 else 0) * v j
      = (if j = Fin.rev i then v j else 0) - (if h : 0 < i.val then (if j = ⟨n - i.val, by omega⟩ then v j else 0) else 0) := by
    intro j
    have hj := j.isLt
    have hi := i.isLt
    by_cases h1 : i.val + j.val + 1 = n
    · have e : j = Fin.rev i := by ext; simp [Fin.val_rev]; omega
      rw [if_pos h1, if_pos e]
      split_ifs with h2 h3 <;> first | (exfalso; simp [Fin.ext_iff] at h3; omega) | ring
    · have e : j ≠ Fin.rev i := by intro e; apply h1; rw [e]; simp [Fin.val_rev]; omega
      rw [if_neg h1, if_neg e]
      by_cases h2 : i.val + j.val = n
      · rw [if_pos h2]
        have hp : 0 < i.val := by omega
        rw [dif_pos hp, if_pos (by ext; simp; omega)]; ring
      · rw [if_neg h2]
        split_ifs with h3 h4 <;> first | (exfalso; simp [Fin.ext_iff] at h4; omega) | ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split_ifs with h
  · simp [Finset.sum_ite_eq']
  · simp

noncomputable def E {n : ℕ} (v : Fin n → ℝ) (m : ℕ) : ℝ := if h : m < n then v ⟨m, h⟩ else 0

theorem E_val {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : E v i.val = v i := by
  simp [E, i.isLt]

theorem hAvE (n : ℕ) (v : Fin n → ℝ) (i : Fin n) :
    (A n *ᵥ v) i = E v (n - 1 - i.val) - (if 0 < i.val then E v (n - i.val) else 0) := by
  rw [hAv]
  have h1 : v (Fin.rev i) = E v (n - 1 - i.val) := by
    rw [← E_val v (Fin.rev i)]; simp only [Fin.val_rev]; congr 1; omega
  rw [h1]
  by_cases hi : 0 < i.val
  · rw [dif_pos hi, if_pos hi]
    have : (⟨n - i.val, by omega⟩ : Fin n).val = n - i.val := rfl
    rw [← E_val v ⟨n - i.val, by omega⟩]
  · rw [dif_neg hi, if_neg hi]

theorem hA2E (n : ℕ) (v : Fin n → ℝ) (i : Fin n) :
    (A n ^ 2 *ᵥ v) i = E v i.val - E v (i.val + 1)
      - (if 0 < i.val then E v (i.val - 1) - E v i.val else 0) := by
  rw [pow_two, ← mulVec_mulVec, hAvE]
  have hi := i.isLt
  have k1 : E (A n *ᵥ v) (n - 1 - i.val) = E v i.val - E v (i.val + 1) := by
    have hlt : n - 1 - i.val < n := by omega
    rw [show E (A n *ᵥ v) (n - 1 - i.val) = (A n *ᵥ v) ⟨n - 1 - i.val, hlt⟩ by simp [E, hlt], hAvE]
    simp only
    have e1 : n - 1 - (n - 1 - i.val) = i.val := by omega
    rw [e1]
    by_cases h : 0 < n - 1 - i.val
    · rw [if_pos h]; congr 2; omega
    · rw [if_neg h]
      have : i.val + 1 = n := by omega
      rw [this]; simp [E]
  rw [k1]
  by_cases h0 : 0 < i.val
  · rw [if_pos h0, if_pos h0]
    have hlt : n - i.val < n := by omega
    rw [show E (A n *ᵥ v) (n - i.val) = (A n *ᵥ v) ⟨n - i.val, hlt⟩ by simp [E, hlt], hAvE]
    simp only
    have e1 : n - 1 - (n - i.val) = i.val - 1 := by omega
    have e2 : n - (n - i.val) = i.val := by omega
    rw [e1, e2, if_pos (by omega)]
  · rw [if_neg h0, if_neg h0]

end OMA.P_arxiv_1912_07481

open OMA.P_arxiv_1912_07481 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1912_07481.main := by
  refine ⟨?_, ?_⟩
  · intro n k v hk hkn hv i hi
    rw [hA2E]
    have z : ∀ m, k ≤ m → E v m = 0 := by
      intro m hm; unfold E; split_ifs with h
      · exact hv ⟨m, h⟩ hm
      · rfl
    rw [z i (by omega), z (i + 1) (by omega), if_pos (by omega), z (i - 1) (by omega)]; ring
  · intro n α hn hα
    set s := Real.sqrt ((2 + α) ^ 2 - 4) with hs
    have hss : s ^ 2 = (2 + α) ^ 2 - 4 := by rw [hs, Real.sq_sqrt (by nlinarith)]
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hsα : α < s := by nlinarith
    have hs2 : s < 2 + α := by nlinarith
    have hqdef : q α = ((2 + α) - s) / 2 := rfl
    have hq0 : 0 < q α := by rw [hqdef]; linarith
    have hq1 : q α < 1 := by rw [hqdef]; linarith
    have hqeq : 1 - (2 + α) * q α + q α ^ 2 = 0 := by rw [hqdef]; linear_combination (1 / 4) * hss
    have hqmin : ∀ t : ℝ, 1 - (2 + α) * t + t ^ 2 = 0 → q α ≤ t := by
      intro t ht
      have hf : (t - q α) * (t - ((2 + α) + s) / 2) = 0 := by
        rw [hqdef]; linear_combination ht - (1 / 4) * hss
      rcases mul_eq_zero.1 hf with h | h
      · linarith
      · rw [hqdef]; linarith
    set M := A n ^ 2 + α • (1 : Matrix (Fin n) (Fin n) ℝ) with hMdef
    have hM : ∀ (z : Fin n → ℝ) i, (M *ᵥ z) i = (A n ^ 2 *ᵥ z) i + α * z i := by
      intro z i; simp [M, add_mulVec, smul_mulVec]
    have hAsym : (A n)ᵀ = A n := by
      ext i j; simp only [transpose_apply, A]; rw [add_comm j.val i.val]
    have hdn : ∀ z : Fin n → ℝ, 0 ≤ z ⬝ᵥ z := fun z =>
      Finset.sum_nonneg (fun i _ => mul_self_nonneg (z i))
    have hquad : ∀ z : Fin n → ℝ, z ⬝ᵥ (M *ᵥ z) = (A n *ᵥ z) ⬝ᵥ (A n *ᵥ z) + α * (z ⬝ᵥ z) := by
      intro z
      rw [hMdef, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul,
        pow_two, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hAsym, smul_eq_mul]
    have hpos : ∀ z : Fin n → ℝ, α * (z ⬝ᵥ z) ≤ z ⬝ᵥ (M *ᵥ z) := by
      intro z; rw [hquad]; linarith [hdn (A n *ᵥ z)]
    have hinj : Function.Injective M.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro z hz
      have h1 := hpos z
      rw [show M *ᵥ z = 0 from hz, dotProduct_zero] at h1
      have h2 : z ⬝ᵥ z = 0 := le_antisymm (by nlinarith [hdn z]) (hdn z)
      exact dotProduct_self_eq_zero.1 h2
    obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective.1 hinj) (e1 n)
    have hy' : M *ᵥ y = e1 n := hy
    refine ⟨⟨hq0, hq1, hqeq, hqmin⟩, y, hy', fun z hz => hinj (hz.trans hy'.symm), ?_⟩
    set Q := q α with hQ
    have hd : 1 - Q ≠ 0 := by linarith
    set c := Q ^ (n + 1) / (1 - Q) with hc
    have hc0 : 0 < c := div_pos (pow_pos hq0 _) (by linarith)
    have hrec : ∀ m : ℕ, Q ^ (m + 2) = (2 + α) * Q ^ (m + 1) - Q ^ m := by
      intro m; linear_combination (Q ^ m) * hqeq
    have hE : ∀ m : ℕ, E (yhat n α) m = if m < n then Q ^ (m + 1) / (1 - Q) else 0 := by
      intro m; unfold E yhat; split_ifs <;> rfl
    have hres : ∀ i : Fin n, (M *ᵥ yhat n α) i = e1 n i + (if i.val + 1 = n then c else 0) := by
      intro i
      have hi := i.isLt
      rw [hM, hA2E, ← E_val (yhat n α) i]
      simp only [hE, e1, if_pos hi]
      rcases Nat.eq_zero_or_pos i.val with h0 | h0
      · have a1 : ¬ (0 < i.val) := by omega
        have a0 : i.val = 0 := h0
        by_cases hlast : 1 < n
        · have a2 : i.val + 1 < n := by omega
          have a3 : ¬ (i.val + 1 = n) := by omega
          simp only [a1, a2, a3, if_true, if_false, sub_zero, add_zero]
          simp only [a0]
          try simp only [lt_self_iff_false, if_false, if_true, ite_true, ite_false, Nat.lt_irrefl, not_true_eq_false, sub_zero, add_zero, mul_one, mul_zero]
          field_simp
          first | linear_combination (-1) * hqeq | linear_combination hqeq | linear_combination (1 - Q) * hqeq | linear_combination (Q - 1) * hqeq
        · have hn1 : n = 1 := by omega
          have a2 : ¬ (i.val + 1 < n) := by omega
          have a3 : i.val + 1 = n := by omega
          simp only [a1, a2, a3, if_true, if_false, sub_zero]
          simp only [a0, hc, hn1]
          try simp only [lt_self_iff_false, if_false, if_true, ite_true, ite_false, Nat.lt_irrefl, not_true_eq_false, sub_zero, add_zero, mul_one, mul_zero]
          field_simp
          first | linear_combination (-1) * hqeq | linear_combination hqeq | linear_combination (1 - Q) * hqeq | linear_combination (Q - 1) * hqeq
      · obtain ⟨j, hj⟩ : ∃ j, i.val = j + 1 := ⟨i.val - 1, by omega⟩
        have a1 : ¬ (i.val = 0) := by omega
        have a4 : i.val - 1 < n := by omega
        have a5 : i.val - 1 + 1 = i.val := by omega
        by_cases hlast : i.val + 1 < n
        · have a3 : ¬ (i.val + 1 = n) := by omega
          simp only [hlast, h0, a1, a3, a4, if_true, if_false, add_zero]
          simp only [a5, hj, Nat.add_sub_cancel]
          rw [show j + 1 + 1 + 1 = j + 1 + 2 by ring, hrec (j + 1),
            show j + 1 + 1 = j + 2 by ring, hrec j]
          field_simp; ring
        · have a3 : i.val + 1 = n := by omega
          simp only [hlast, h0, a1, a3, a4, if_true, if_false, sub_zero, zero_add]
          have hn' : n = j + 2 := by omega
          simp only [a5, hc, hj, hn', lt_self_iff_false, if_false, sub_zero, Nat.add_sub_cancel]
          try simp only [lt_self_iff_false, if_false, if_true, ite_true, ite_false, Nat.lt_irrefl, not_true_eq_false, sub_zero, add_zero, mul_one, mul_zero]
          rw [show j + 2 + 1 = j + 1 + 2 by ring, hrec (j + 1),
            show j + 1 + 1 = j + 2 by ring, hrec j]
          field_simp; ring
    set w : Fin n → ℝ := fun i => yhat n α i - y i with hw
    set r : Fin n → ℝ := fun i => if i.val + 1 = n then c else 0 with hr
    have hMw : M *ᵥ w = r := by
      have : w = yhat n α - y := rfl
      rw [this, mulVec_sub, hy']
      funext i
      rw [Pi.sub_apply, hres]; simp [r]
    have hT : α * (w ⬝ᵥ w) ≤ w ⬝ᵥ r := by rw [← hMw]; exact hpos w
    have hr2 : r ⬝ᵥ r = c ^ 2 := by
      simp only [dotProduct, hr]
      rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
      · simp only; rw [if_pos (by omega)]; ring
      · intro b _ hb
        rw [if_neg]; · ring
        intro h; apply hb; ext; simp; omega
      · simp
    have hCS : (w ⬝ᵥ r) ^ 2 ≤ (w ⬝ᵥ w) * (r ⬝ᵥ r) := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w r
      simpa [dotProduct, sq] using this
    rw [hr2] at hCS
    have hS : ∑ i, (yhat n α i - y i) ^ 2 = w ⬝ᵥ w := by
      simp only [dotProduct, hw, sq]
    rw [hS]
    set S := w ⬝ᵥ w with hSdef
    have hS0 : 0 ≤ S := hdn w
    have hsq := Real.sq_sqrt hS0
    have hsq0 := Real.sqrt_nonneg S
    have hTabs : w ⬝ᵥ r ≤ Real.sqrt S * c := by
      have : (w ⬝ᵥ r) ^ 2 ≤ (Real.sqrt S * c) ^ 2 := by rw [mul_pow, hsq]; exact hCS
      exact abs_le_of_sq_le_sq' this (by positivity) |>.2
    have key : α * Real.sqrt S ≤ c := by
      rcases hsq0.eq_or_lt with h | h
      · rw [← h, mul_zero]; exact hc0.le
      · have : α * Real.sqrt S * Real.sqrt S ≤ c * Real.sqrt S := by nlinarith
        exact le_of_mul_le_mul_right this h
    rw [show Q ^ (n + 1) / (α * (1 - Q)) = c / α by rw [hc]; field_simp]
    rw [le_div_iff₀ hα]; linarith
