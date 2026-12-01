import OMAStatements.S_oeis_a224217
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a224217.main := by
  intro b hp
  have hb : b = 6 * (b / 6) + b % 6 := (Nat.div_add_mod b 6).symm
  have hr : b % 6 < 6 := Nat.mod_lt _ (by norm_num)
  generalize b / 6 = q at hb
  generalize b % 6 = r at hb hr
  subst hb
  interval_cases r
  · exfalso
    have hd : 3 ∣ (6 * q + 0) ^ 2 + 4 * (6 * q + 0) + 9 := ⟨12 * q ^ 2 + 8 * q + 3, by ring⟩
    rcases hp.eq_one_or_self_of_dvd 3 hd with h | h
    · omega
    · have := Nat.zero_le (q ^ 2)
      nlinarith
  · exfalso
    have hd : 2 ∣ (6 * q + 1) ^ 2 + 4 * (6 * q + 1) + 9 := ⟨18 * q ^ 2 + 18 * q + 7, by ring⟩
    rcases hp.eq_one_or_self_of_dvd 2 hd with h | h
    · omega
    · have := Nat.zero_le (q ^ 2)
      nlinarith
  · exfalso
    have hd : 3 ∣ (6 * q + 2) ^ 2 + 4 * (6 * q + 2) + 9 := ⟨12 * q ^ 2 + 16 * q + 7, by ring⟩
    rcases hp.eq_one_or_self_of_dvd 3 hd with h | h
    · omega
    · have := Nat.zero_le (q ^ 2)
      nlinarith
  · exfalso
    have hd : 2 ∣ (6 * q + 3) ^ 2 + 4 * (6 * q + 3) + 9 := ⟨18 * q ^ 2 + 30 * q + 15, by ring⟩
    rcases hp.eq_one_or_self_of_dvd 2 hd with h | h
    · omega
    · have := Nat.zero_le (q ^ 2)
      nlinarith
  · omega
  · exfalso
    have hd : 2 ∣ (6 * q + 5) ^ 2 + 4 * (6 * q + 5) + 9 := ⟨18 * q ^ 2 + 42 * q + 27, by ring⟩
    rcases hp.eq_one_or_self_of_dvd 2 hd with h | h
    · omega
    · have := Nat.zero_le (q ^ 2)
      nlinarith
