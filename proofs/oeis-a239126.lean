import OMAStatements.S_oeis_a239126
import Mathlib

open OMA.S_oeis_a239126

namespace OMA.P

lemma ups_odd (k x : ℕ) (hx : x % 2 = 1) : ups (k + 2) x = 1 + ups k ((3 * x + 1) / 2) := by
  rw [show ups (k + 2) x = if x % 2 = 1 then 1 + ups (k + 1) (3 * x + 1) else ups (k + 1) (x / 2)
    from rfl, if_pos hx]
  rw [show ups (k + 1) (3 * x + 1) = if (3 * x + 1) % 2 = 1 then 1 + ups k (3 * (3 * x + 1) + 1)
    else ups k ((3 * x + 1) / 2) from rfl, if_neg (by omega)]

lemma ups_even (k x : ℕ) (hx : ¬ x % 2 = 1) : ups (k + 1) x = ups k (x / 2) := by
  rw [show ups (k + 1) x = if x % 2 = 1 then 1 + ups k (3 * x + 1) else ups k (x / 2)
    from rfl, if_neg hx]

lemma ups_bound (k : ℕ) : ∀ x : ℕ, ups k x ≤ (k + 1) / 2 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x
    rcases k with _ | _ | k
    · exact Nat.zero_le _
    · by_cases hx : x % 2 = 1
      · rw [show ups (0 + 1) x = if x % 2 = 1 then 1 + ups 0 (3 * x + 1) else ups 0 (x / 2)
          from rfl, if_pos hx]
        exact le_refl _
      · rw [ups_even 0 x hx]
        exact Nat.zero_le _
    · by_cases hx : x % 2 = 1
      · rw [ups_odd k x hx]
        have := ih k (by omega) ((3 * x + 1) / 2)
        omega
      · rw [ups_even (k + 1) x hx]
        have := ih (k + 1) (by omega) (x / 2)
        omega

lemma fol_iff (n : ℕ) : ∀ m : ℕ, followsUD n m ↔ 2 ^ (n + 1) ∣ m + 1 := by
  induction n with
  | zero =>
    intro m
    show m % 2 = 1 ↔ 2 ^ 1 ∣ m + 1
    rw [pow_one]
    omega
  | succ n ih =>
    intro m
    show (m % 2 = 1 ∧ followsUD n ((3 * m + 1) / 2)) ↔ 2 ^ (n + 1 + 1) ∣ m + 1
    rw [ih]
    constructor
    · rintro ⟨hodd, hd⟩
      have e : (3 * m + 1) / 2 + 1 = 3 * ((m + 1) / 2) := by omega
      rw [e] at hd
      have hc : Nat.Coprime (2 ^ (n + 1)) 3 := Nat.Coprime.pow_left _ (by norm_num)
      have hd2 : 2 ^ (n + 1) ∣ (m + 1) / 2 := (Nat.Coprime.dvd_mul_left hc).1 hd
      have e2 : m + 1 = 2 * ((m + 1) / 2) := by omega
      rw [e2, pow_succ, mul_comm]
      exact Nat.mul_dvd_mul_left 2 hd2
    · intro hd
      have h2 : 2 ∣ m + 1 := Dvd.dvd.trans (dvd_pow_self 2 (by omega)) hd
      have hodd : m % 2 = 1 := by omega
      refine ⟨hodd, ?_⟩
      have e : (3 * m + 1) / 2 + 1 = 3 * ((m + 1) / 2) := by omega
      rw [e]
      obtain ⟨c, hc⟩ := hd
      have e3 : m + 1 = 2 * (2 ^ (n + 1) * c) := by rw [hc]; ring
      have e4 : (m + 1) / 2 = 2 ^ (n + 1) * c := by omega
      rw [e4]
      exact Dvd.dvd.mul_left (Dvd.intro c rfl) 3

lemma ups_fol (n : ℕ) : ∀ m : ℕ, followsUD n m → ups (2 * n) m = n := by
  induction n with
  | zero => intro m _; rfl
  | succ n ih =>
    intro m h
    have h' : m % 2 = 1 ∧ followsUD n ((3 * m + 1) / 2) := h
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, ups_odd _ _ h'.1, ih _ h'.2]
    omega

end OMA.P

open OMA.P

theorem OMA.solution : type_of% @OMA.S_oeis_a239126.main := by
  intro n hn m
  refine ⟨?_, ?_⟩
  · rw [fol_iff]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_, hc⟩
      by_contra h
      have h0 : c = 0 := by omega
      subst h0
      simp at hc
    · rintro ⟨k, _, hk⟩
      exact ⟨k, hk⟩
  · intro h
    refine ⟨ups_fol n m h, fun x => ?_⟩
    have := ups_bound (2 * n) x
    omega
