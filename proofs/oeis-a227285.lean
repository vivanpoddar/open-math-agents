import OMAStatements.S_oeis_a227285
import Mathlib

open OMA.S_oeis_a227285

namespace OMA.P

lemma F : ∀ p ≤ 7, ∀ d ≤ 7, 0 < d → ¬ ∀ i < 9, (p + i * d).Prime := by decide

lemma dv (q p d : ℕ) (hq : q.Prime) (hq7 : q ≤ 7)
    (hres : ∀ r < q, ∀ s < q, s ≠ 0 → ∃ i < q, (r + i * s) % q = 0)
    (hd : 0 < d) (h : ∀ i < 9, (p + i * d).Prime) : q ∣ d := by
  by_contra hnd
  have hs : d % q ≠ 0 := fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
  obtain ⟨i0, hi0, hmod⟩ :=
    hres (p % q) (Nat.mod_lt _ hq.pos) (d % q) (Nat.mod_lt _ hq.pos) hs
  have hm : (p + i0 * d) % q = (p % q + i0 * (d % q)) % q :=
    Nat.ModEq.add (Nat.mod_modEq p q).symm (Nat.ModEq.mul_left i0 (Nat.mod_modEq d q).symm)
  have hdiv : q ∣ p + i0 * d := by
    apply Nat.dvd_of_mod_eq_zero
    rw [hm, hmod]
  have hi9 : i0 < 9 := by omega
  have heq : q = p + i0 * d := (Nat.prime_dvd_prime_iff_eq hq (h i0 hi9)).1 hdiv
  rcases Nat.eq_zero_or_pos i0 with rfl | hpos
  · rw [zero_mul, add_zero] at heq
    subst heq
    have h2 := h q (by omega)
    have hdv : q ∣ q + q * d := ⟨1 + d, by ring⟩
    have h3 := (Nat.prime_dvd_prime_iff_eq hq h2).1 hdv
    have h4 : q * d = 0 := by omega
    rcases Nat.mul_eq_zero.1 h4 with h5 | h5
    · have := hq.pos
      omega
    · omega
  · have hdle : d ≤ i0 * d := Nat.le_mul_of_pos_left d hpos
    exact F p (by omega) d (by omega) hd h

end OMA.P

open OMA.P

theorem OMA.solution : type_of% @OMA.S_oeis_a227285.main := by
  refine ⟨⟨by norm_num, 60858179, ?_⟩, ?_⟩
  · intro i hi
    interval_cases i <;> norm_num
  · rintro d ⟨hd, p, h⟩
    have h9 : ∀ i < 9, (p + i * d).Prime := fun i hi => h i (by omega)
    have h2 := dv 2 p d (by norm_num) (by norm_num) (by decide) hd h9
    have h3 := dv 3 p d (by norm_num) (by norm_num) (by decide) hd h9
    have h5 := dv 5 p d (by norm_num) (by norm_num) (by decide) hd h9
    have h7 := dv 7 p d (by norm_num) (by norm_num) (by decide) hd h9
    by_contra hlt
    have hlt' : d < 2310 := by
      have : ¬ (2310 ≤ d) := hlt
      omega
    have h210 : 210 ∣ d := by omega
    have h11 : ¬ 11 ∣ d := by
      intro h11
      omega
    have hs : d % 11 ≠ 0 := fun h0 => h11 (Nat.dvd_of_mod_eq_zero h0)
    have hres : ∀ r < 11, ∀ s < 11, s ≠ 0 → ∃ i < 11, (r + i * s) % 11 = 0 := by decide
    obtain ⟨i0, hi0, hmod⟩ :=
      hres (p % 11) (Nat.mod_lt _ (by norm_num)) (d % 11) (Nat.mod_lt _ (by norm_num)) hs
    have hm : (p + i0 * d) % 11 = (p % 11 + i0 * (d % 11)) % 11 :=
      Nat.ModEq.add (Nat.mod_modEq p 11).symm (Nat.ModEq.mul_left i0 (Nat.mod_modEq d 11).symm)
    have hdiv : 11 ∣ p + i0 * d := by
      apply Nat.dvd_of_mod_eq_zero
      rw [hm, hmod]
    have heq : 11 = p + i0 * d :=
      (Nat.prime_dvd_prime_iff_eq (by norm_num) (h i0 hi0)).1 hdiv
    have hd210 : 210 ≤ d := Nat.le_of_dvd hd h210
    have hi00 : i0 = 0 := by
      by_contra hne
      have hdle : d ≤ i0 * d := Nat.le_mul_of_pos_left d (Nat.pos_of_ne_zero hne)
      omega
    subst hi00
    rw [zero_mul, add_zero] at heq
    subst heq
    obtain ⟨k, rfl⟩ := h210
    have hk1 : 1 ≤ k := by omega
    have hk10 : k ≤ 10 := by omega
    interval_cases k
    · exact absurd (h 1 (by norm_num)) (by norm_num)
    · exact absurd (h 2 (by norm_num)) (by norm_num)
    · exact absurd (h 2 (by norm_num)) (by norm_num)
    · exact absurd (h 1 (by norm_num)) (by norm_num)
    · exact absurd (h 3 (by norm_num)) (by norm_num)
    · exact absurd (h 1 (by norm_num)) (by norm_num)
    · exact absurd (h 2 (by norm_num)) (by norm_num)
    · exact absurd (h 1 (by norm_num)) (by norm_num)
    · exact absurd (h 2 (by norm_num)) (by norm_num)
    · exact absurd (h 4 (by norm_num)) (by norm_num)
