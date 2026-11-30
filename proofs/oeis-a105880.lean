import OMAStatements.S_oeis_a105880
import Mathlib

theorem OMA105880Aux.res (p : ℕ) (h1 : ¬(p % 8 = 1 ∨ p % 8 = 3)) (h2 : p % 3 ≠ 0)
    (h3 : p % 3 ≠ 1) (h4 : p % 2 = 1) : p % 24 = 5 ∨ p % 24 = 23 := by
  rw [← Nat.mod_mod_of_dvd p (by norm_num : 8 ∣ 24)] at h1
  rw [← Nat.mod_mod_of_dvd p (by norm_num : 3 ∣ 24)] at h2 h3
  rw [← Nat.mod_mod_of_dvd p (by norm_num : 2 ∣ 24)] at h4
  have hr : p % 24 < 24 := Nat.mod_lt _ (by norm_num)
  generalize p % 24 = r at *
  interval_cases r <;> simp_all

open OMA.S_oeis_a105880 in
theorem OMA.solution : type_of% @OMA.S_oeis_a105880.main := by
  intro p hp
  have := Fact.mk hp
  have h8 : (-8 : ZMod p) = (-2 : ZMod p) ^ 3 := by ring
  rcases (show p = 2 ∨ 3 ≤ p by have := hp.two_le; omega) with rfl | hp3
  · have e8 : (-8 : ZMod 2) = 0 := by decide +revert
    have e2 : (-2 : ZMod 2) = 0 := by decide +revert
    have hz : ¬ primitive 2 (0 : ZMod 2) := by
      unfold primitive
      rw [show 2 - 1 = 1 from rfl, orderOf_eq_one_iff]
      exact zero_ne_one
    rw [e8, e2]
    exact ⟨⟨fun h => absurd h hz, fun h => absurd h.1 hz⟩, fun h => absurd h hz⟩
  have hg : (-2 : ZMod p) ≠ 0 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      have := neg_eq_zero.mp h
      exact_mod_cast this
    rw [ZMod.natCast_eq_zero_iff] at h2
    have := Nat.le_of_dvd (by norm_num) h2
    omega
  set o := orderOf (-2 : ZMod p) with ho
  have hodvd : o ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hg
  have hopos : 0 < o := Nat.pos_of_ne_zero (by
    intro h0; rw [h0] at hodvd; simp at hodvd; omega)
  have hole : o ≤ p - 1 := Nat.le_of_dvd (by omega) hodvd
  have hord8 : orderOf (-8 : ZMod p) = o / Nat.gcd o 3 := by
    rw [h8, orderOf_pow' _ (by norm_num)]
  have key : primitive p (-8) ↔ primitive p (-2) ∧ p % 3 ≠ 1 := by
    unfold primitive
    rw [hord8, ← ho]
    have hd : Nat.gcd o 3 ∣ 3 := Nat.gcd_dvd_right o 3
    rcases (Nat.dvd_prime Nat.prime_three).1 hd with hd1 | hd3
    · rw [hd1, Nat.div_one]
      constructor
      · intro h
        refine ⟨h, fun h31 => ?_⟩
        have h3o : 3 ∣ o := by rw [h]; omega
        have := Nat.gcd_eq_right h3o
        omega
      · exact fun h => h.1
    · rw [hd3]
      have h3o : 3 ∣ o := hd3 ▸ Nat.gcd_dvd_left o 3
      constructor
      · intro h; omega
      · rintro ⟨h, h31⟩
        rw [h] at h3o
        omega
  refine ⟨key, fun h => ?_⟩
  obtain ⟨hprim, h31⟩ := key.1 h
  have hne3 : p ≠ 3 := by
    rintro rfl
    have e : (-2 : ZMod 3) = 1 := rfl
    unfold primitive at hprim
    rw [e, orderOf_one] at hprim
    omega
  have hnsq : ¬ IsSquare (-2 : ZMod p) := by
    rintro ⟨b, hb⟩
    have hb0 : b ≠ 0 := by rintro rfl; rw [mul_zero] at hb; exact hg hb
    have hpow : (-2 : ZMod p) ^ ((p - 1) / 2) = 1 := by
      rw [hb, ← sq, ← pow_mul]
      have : 2 * ((p - 1) / 2) = p - 1 := by
        have := hp.eq_one_or_self_of_dvd 2
        rcases hp.eq_two_or_odd with h2 | hodd
        · omega
        · omega
      rw [this, ZMod.pow_card_sub_one_eq_one hb0]
    have := orderOf_dvd_of_pow_eq_one hpow
    unfold primitive at hprim
    rw [hprim] at this
    have := Nat.le_of_dvd (by omega) this
    omega
  rw [ZMod.exists_sq_eq_neg_two_iff (by omega)] at hnsq
  have h30 : p % 3 ≠ 0 := fun h0 =>
    hne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.dvd_of_mod_eq_zero h0)).symm
  rcases hp.eq_two_or_odd with h2 | hodd
  · omega
  · exact OMA105880Aux.res p hnsq h30 h31 hodd
