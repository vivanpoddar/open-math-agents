import OMAStatements.S_mse_1697145
import Mathlib

namespace OMA.P_mse_1697145
open OMA.S_mse_1697145

theorem lift (p : ℕ) (h36 : p ∣ 2 ^ 36 - 1) (hc : p ∣ 140100870) (j n : ℕ)
    (hd : p ∣ 78557 * 2 ^ (n % 36) + 1) : p ∣ coefficient j * 2 ^ n + 1 := by
  have hc' := (ZMod.natCast_eq_zero_iff _ _).mpr hc
  have h36' := (ZMod.natCast_eq_zero_iff _ _).mpr h36
  rw [Nat.cast_sub (Nat.one_le_two_pow), sub_eq_zero, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one] at h36'
  rw [← ZMod.natCast_eq_zero_iff] at hd ⊢
  unfold coefficient
  push_cast at hd hc' ⊢
  rw [hc', zero_mul, add_zero]
  rw [← Nat.div_add_mod n 36, pow_add, pow_mul, h36', one_pow, one_mul]
  exact hd

end OMA.P_mse_1697145

open OMA.S_mse_1697145 in
theorem OMA.solution : type_of% @OMA.S_mse_1697145.main := by
  intro j
  constructor
  · unfold coefficient
    exact ⟨39278 + 70050435 * j, by ring⟩
  · intro n hprime
    have hN : 78557 ≤ coefficient j * 2 ^ n + 1 := by
      unfold coefficient
      have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      nlinarith
    have fin : ∀ p : ℕ, 1 < p → p < 78557 → p ∣ 2 ^ 36 - 1 → p ∣ 140100870 →
        p ∣ 78557 * 2 ^ (n % 36) + 1 → False := by
      intro p h1 h2 a b c
      have hd := OMA.P_mse_1697145.lift p a b j n c
      rcases hprime.eq_one_or_self_of_dvd p hd with h | h <;> omega
    have hr : n % 36 < 36 := Nat.mod_lt _ (by norm_num)
    have cover : ∀ r < 36, 3 ∣ 78557 * 2 ^ r + 1 ∨ 5 ∣ 78557 * 2 ^ r + 1 ∨
        7 ∣ 78557 * 2 ^ r + 1 ∨ 13 ∣ 78557 * 2 ^ r + 1 ∨ 19 ∣ 78557 * 2 ^ r + 1 ∨
        37 ∣ 78557 * 2 ^ r + 1 ∨ 73 ∣ 78557 * 2 ^ r + 1 := by
      decide +kernel
    rcases cover _ hr with h | h | h | h | h | h | h
    · exact fin 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    · exact fin 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    · exact fin 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    · exact fin 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    · exact fin 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    · exact fin 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    · exact fin 73 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
