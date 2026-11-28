import OMAStatements.S_oeis_a069972
import Mathlib

namespace OMA.P069972

open OMA.S_oeis_a069972

lemma two_tri (k : ℕ) : 2 * triangular k = k * (k + 1) := by
  unfold triangular
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd

lemma key (n : ℕ) : a n = ∑ d ∈ Finset.Icc 1 n, if triangular d ∣ n then d else 0 := by
  unfold a
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc]
  have h2 := two_tri k
  constructor
  · rintro ⟨⟨hk1, hk2⟩, hk, hk'⟩
    have hcop : Nat.Coprime k (k + 1) := by simp
    have hd2 : k * (k + 1) ∣ 2 * n := hcop.mul_dvd_of_dvd_of_dvd hk hk'
    rw [← h2] at hd2
    have hd : triangular k ∣ n := Nat.dvd_of_mul_dvd_mul_left (by norm_num) hd2
    have hle : triangular k ≤ n := Nat.le_of_dvd hpos hd
    have hkT : k ≤ triangular k := by
      unfold triangular
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      exact Nat.mul_le_mul_left k (by omega)
    exact ⟨⟨hk1, by omega⟩, hd⟩
  · rintro ⟨⟨hk1, hk2⟩, hd⟩
    have hd2 : k * (k + 1) ∣ 2 * n := by
      rw [← h2]
      exact Nat.mul_dvd_mul_left 2 hd
    exact ⟨⟨hk1, by omega⟩, (dvd_mul_right k (k + 1)).trans hd2, (dvd_mul_left (k + 1) k).trans hd2⟩

end OMA.P069972

theorem OMA.solution : type_of% @OMA.S_oeis_a069972.main := by
  unfold OMA.S_oeis_a069972.lambert
  ext n
  simp only [PowerSeries.coeff_mk]
  exact OMA.P069972.key n
