import OMAStatements.S_oeis_a268318
import Mathlib

open OMA.S_oeis_a268318

namespace OMA.P

lemma total_eq (h w : ℕ) (hh : 0 < h) (hw : 0 < w) (hc : Nat.Coprime w h) :
    total h w = h + (w - 1) := by
  unfold total diagonalRow
  simp only [if_neg hw.ne']
  rw [Finset.sum_add_distrib]
  have e1 : ∑ _r ∈ Finset.range h, 1 = h := by simp
  have hall : (Finset.Ioo 0 w).filter (fun j => ¬ w ∣ j * h) = Finset.Ioo 0 w := by
    apply Finset.filter_true_of_mem
    intro j hj hd
    have hj' := Finset.mem_Ioo.1 hj
    have : w ∣ j := (Nat.Coprime.dvd_mul_right hc).1 hd
    have := Nat.le_of_dvd hj'.1 this
    omega
  have e2 : ∑ r ∈ Finset.range h,
      (((Finset.Ioo 0 w).filter (fun j => ¬ w ∣ j * h)).filter (fun j => j * h / w = r)).card
        = w - 1 := by
    rw [hall, ← Finset.card_eq_sum_card_fiberwise (f := fun j => j * h / w)]
    · simp
    · intro j hj
      have hj' := Finset.mem_Ioo.1 hj
      have hlt : j * h / w < h := by
        apply Nat.div_lt_of_lt_mul
        exact Nat.mul_lt_mul_of_pos_right hj'.2 hh
      simpa using hlt
  rw [e1, e2]

lemma fib_cop (n : ℕ) : Nat.Coprime (Nat.fib (n + 1)) (Nat.fib n) :=
  (Nat.fib_coprime_fib_succ n).symm

lemma t1 (n : ℕ) : total (Nat.fib (n + 1)) (Nat.fib n) = Nat.fib (n + 2) - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · decide
  · have hw : 0 < Nat.fib n := Nat.fib_pos.2 hn
    have f2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
    rw [total_eq _ _ (Nat.fib_pos.2 (by omega)) hw (Nat.fib_coprime_fib_succ n), f2]
    omega

lemma t2 (n : ℕ) : total (Nat.fib n) (Nat.fib (n + 1)) = Nat.fib (n + 2) - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · decide
  · have hw : 0 < Nat.fib (n + 1) := Nat.fib_pos.2 (Nat.succ_pos n)
    have f2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
    rw [total_eq _ _ (Nat.fib_pos.2 hn) hw (fib_cop n), f2]
    omega

end OMA.P

open OMA.P

theorem OMA.solution : type_of% @OMA.S_oeis_a268318.main := by
  intro n
  refine ⟨t1 n, t2 n, ?_⟩
  unfold voids
  rw [t1 (n + 1), t1 n]
  have f2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have f3 : Nat.fib (n + 1 + 2) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  have hb : 0 < Nat.fib (n + 1) := Nat.fib_pos.2 (Nat.succ_pos n)
  have hc2 : 2 * (Nat.fib (n + 1)).choose 2 = Nat.fib (n + 1) * (Nat.fib (n + 1) - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
  have hac : Nat.fib n = 0 → Nat.fib (n + 1) = 1 := by
    intro h0
    have : n = 0 := Nat.fib_eq_zero.1 h0
    subst this
    rfl
  rw [hc2, show n + 1 + 1 = n + 2 from rfl, f3, f2]
  generalize Nat.fib n = a at *
  generalize Nat.fib (n + 1) = b at *
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have e1 : (a + (c + 1)) * (c + 1) = a * c + a + c * c + 2 * c + 1 := by ring
  have e2 : (c + 1) * a = a * c + a := by ring
  have e3 : (c + 1) * c = c * c + c := by ring
  have hP : c ≤ a * c := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · have h1 := hac h0
      have hc0 : c = 0 := by omega
      subst hc0
      simp
    · exact Nat.le_mul_of_pos_left c h0
  rw [e1, e2, e3]
  generalize a * c = P at hP ⊢
  generalize c * c = Q
  omega
