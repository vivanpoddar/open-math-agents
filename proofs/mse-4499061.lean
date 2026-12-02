import OMAStatements.S_mse_4499061
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4499061.main := by
  intro p hp h2
  obtain ⟨m, rfl⟩ : ∃ m, p = 2 * m + 1 := by
    rcases hp.eq_two_or_odd' with h | h
    · exact absurd h h2
    · obtain ⟨m, hm⟩ := h; exact ⟨m, hm⟩
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; exact absurd hp (by norm_num)
    · exact h
  show (2 ^ (2 * m + 1) - 1) - 2 ^ (2 * m + 1 - 1) =
      (2 ^ ((2 * m + 1 - 1) / 2) + 1) * (2 ^ ((2 * m + 1 - 1) / 2) - 1) ∧
    (2 ^ ((2 * m + 1 - 1) / 2) + 1) - (2 ^ ((2 * m + 1 - 1) / 2) - 1) = 2 ∧
    Nat.Coprime (2 ^ ((2 * m + 1 - 1) / 2) + 1) (2 ^ ((2 * m + 1 - 1) / 2) - 1)
  rw [show (2 * m + 1 - 1) / 2 = m by omega, show 2 * m + 1 - 1 = 2 * m by omega,
    pow_succ, pow_mul]
  have hX : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
  have hodd : (2 ^ m - 1) % 2 = 1 := by
    have : 2 ^ m % 2 = 0 := by
      obtain ⟨r, hr⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
      rw [hr, pow_succ]; simp
    omega
  have hsq : ((2 : ℕ) ^ 2) ^ m = 2 ^ m * 2 ^ m := by
    rw [sq, mul_pow]
  rw [hsq]
  generalize 2 ^ m = X at *
  obtain ⟨Z, rfl⟩ : ∃ Z, X = Z + 1 := ⟨X - 1, by omega⟩
  refine ⟨?_, by omega, ?_⟩
  · have e1 : (Z + 1) * (Z + 1) * 2 - 1 - (Z + 1) * (Z + 1) = (Z + 1) * (Z + 1) - 1 := by
      generalize (Z + 1) * (Z + 1) = Y; omega
    rw [e1, show Z + 1 + 1 = Z + 2 by ring, show Z + 1 - 1 = Z by omega]
    apply Nat.sub_eq_of_eq_add
    ring
  · rw [show Z + 1 + 1 = Z + 2 by omega, show Z + 1 - 1 = Z by omega]
    rw [show Z + 1 - 1 = Z by omega] at hodd
    have h1 := Nat.gcd_dvd_left (Z + 2) Z
    have h2 := Nat.gcd_dvd_right (Z + 2) Z
    have hg1 : Nat.gcd (Z + 2) Z ∣ 2 := by
      have h3 : Nat.gcd (Z + 2) Z ∣ Z + 2 - Z := by
        first
        | exact Nat.dvd_sub h1 h2
        | exact Nat.dvd_sub' h1 h2
      simpa using h3
    show Nat.gcd (Z + 2) Z = 1
    rcases (Nat.dvd_prime Nat.prime_two).mp hg1 with h | h
    · exact h
    · rw [h] at h2; omega
