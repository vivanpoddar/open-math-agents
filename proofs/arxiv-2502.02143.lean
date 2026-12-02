import OMAStatements.S_arxiv_2502_02143
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_02143.main := by
  intro r k s d hgcd hr1 hr2 hD
  have hQ : (r ^ 2 - 1) * (k ^ 2 * d - r * s) ≠ 0 := by
    apply mul_ne_zero
    · have : r ^ 2 - 1 = (r - 1) * (r + 1) := by ring
      rw [this]
      exact mul_ne_zero (sub_ne_zero.mpr hr1) (by intro h; apply hr2; linarith)
    · exact hD.ne'
  have hE : 0 < Nat.totient ((r ^ 2 - 1) * (k ^ 2 * d - r * s)).natAbs :=
    Nat.totient_pos.mpr (Int.natAbs_pos.mpr hQ)
  refine ⟨(1 - k) * r ^ (Nat.totient ((r ^ 2 - 1) * (k ^ 2 * d - r * s)).natAbs - 1), ?_⟩
  set E := Nat.totient ((r ^ 2 - 1) * (k ^ 2 * d - r * s)).natAbs with hEdef
  set t := (1 - k) * r ^ (E - 1) with ht
  show Nat.Coprime _ _
  apply Nat.coprime_of_dvd
  intro p hp hpA hpg
  haveI := Fact.mk hp
  have hA0 : (((r ^ 2 - 1) * (s + 2 * k * t * d + r * t ^ 2 * d) : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.natCast_dvd.mpr hpA)
  have hg0 : ((k + r * t : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.natCast_dvd.mpr hpg)
  push_cast at hA0 hg0
  by_cases hr : (r : ZMod p) = 0
  · have hk : (k : ZMod p) = 0 := by rw [hr, zero_mul, add_zero] at hg0; exact hg0
    have hs : (s : ZMod p) = 0 := by
      rw [hr, hk] at hA0
      have : (-1 : ZMod p) * s = 0 := by rw [← hA0]; ring
      simpa using this
    have dr : p ∣ r.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hr)
    have dk : p ∣ k.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hk)
    have ds : p ∣ s.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hs)
    have h1 : p ∣ Int.gcd r k := Nat.dvd_gcd dr dk
    have h2 : p ∣ Int.gcd (Int.gcd r k : ℤ) s := by
      show p ∣ Nat.gcd (Int.natAbs (Int.gcd r k : ℤ)) s.natAbs
      rw [Int.natAbs_natCast]
      exact Nat.dvd_gcd h1 ds
    rw [hgcd] at h2
    exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
  · have hrt : (r : ZMod p) * t = -k := by linear_combination hg0
    have hQ0 : (((r ^ 2 - 1) * (k ^ 2 * d - r * s) : ℤ) : ZMod p) = 0 := by
      push_cast
      rcases mul_eq_zero.mp hA0 with h | h
      · rw [h, zero_mul]
      · have : ((k : ZMod p) ^ 2 * d - r * s) = 0 := by
          linear_combination (-(r : ZMod p)) * h + ((d : ZMod p) * (r * t + k)) * hrt
        rw [this, mul_zero]
    have hpQ : p ∣ ((r ^ 2 - 1) * (k ^ 2 * d - r * s)).natAbs :=
      Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hQ0)
    have hpE : p - 1 ∣ E := by
      have := Nat.totient_dvd_of_dvd hpQ
      rwa [Nat.totient_prime hp] at this
    obtain ⟨c, hc⟩ := hpE
    have hrE : (r : ZMod p) ^ E = 1 := by
      rw [hc, pow_mul, ZMod.pow_card_sub_one_eq_one hr, one_pow]
    have : (r : ZMod p) * t = 1 - k := by
      rw [ht]; push_cast
      calc (r : ZMod p) * ((1 - k) * r ^ (E - 1)) = (1 - k) * r ^ (E - 1 + 1) := by ring
        _ = 1 - k := by rw [Nat.sub_add_cancel hE, hrE, mul_one]
    rw [this] at hrt
    have h01 : (1 : ZMod p) = 0 := by linear_combination hrt
    exact one_ne_zero h01
