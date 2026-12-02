import OMAStatements.S_arxiv_2011_03268
import Mathlib

namespace OMA.P_arxiv_2011_03268

theorem gs_mul (x a b : ℕ) :
    ∑ i ∈ Finset.range (a * b), x ^ i =
      (∑ i ∈ Finset.range a, x ^ i) * ∑ j ∈ Finset.range b, (x ^ a) ^ j := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add, ← pow_mul]; ring

theorem dvd_gs_prime (l x : ℕ) (hx : (x : ZMod l) = 1) :
    l ∣ ∑ i ∈ Finset.range l, x ^ i := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  simp [hx]

theorem dvd_gs_pow (l : ℕ) (e : ℕ) : ∀ (x c : ℕ), (x : ZMod l) = 1 →
    l ^ e ∣ ∑ i ∈ Finset.range (l ^ e * c), x ^ i := by
  induction e with
  | zero => intro x c _; simp
  | succ e ih =>
    intro x c hx
    rw [show l ^ (e + 1) * c = l * (l ^ e * c) by ring, gs_mul, pow_succ, mul_comm (l ^ e) l]
    apply mul_dvd_mul (dvd_gs_prime l x hx)
    apply ih
    push_cast; rw [hx, one_pow]

end OMA.P_arxiv_2011_03268

open OMA.P_arxiv_2011_03268 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2011_03268.main := by
  intro N p q hp hpN hq1 hqN hqp d N' q' hd hN hq k _
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro l e hl hle
  have hl' : l.Prime := hl
  rcases Nat.eq_zero_or_pos e with he | he
  · subst he; simp
  obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  have hlN : l ∣ N := (dvd_pow_self l (Nat.succ_ne_zero e)).trans hle
  have hcop : Nat.Coprime p l := Nat.Coprime.coprime_dvd_right hlN hpN
  have hp1 : 1 ≤ p := hp.one_lt.le
  by_cases hA : l ∣ p - 1
  · -- p ≡ 1 mod l, so l divides d and l ^ e divides the length of the sum
    have hpl : (p : ZMod l) = 1 := by
      have h0 : ((p - 1 : ℕ) : ZMod l) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hA
      rw [Nat.cast_sub hp1, Nat.cast_one, sub_eq_zero] at h0
      exact h0
    have hlq : l ∣ q - 1 := by
      have h1 : ((N : ℤ)) ∣ (p : ℤ) - q := hqp.dvd
      have h2 : (l : ℤ) ∣ (p : ℤ) - q := (Int.natCast_dvd_natCast.mpr hlN).trans h1
      have h3 : (l : ℤ) ∣ ((p - 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hA
      have h4 : (l : ℤ) ∣ ((q - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub hq1, Nat.cast_one]
        rw [Nat.cast_sub hp1, Nat.cast_one] at h3
        have := dvd_sub h3 h2
        rwa [show (p : ℤ) - 1 - (p - q) = q - 1 by ring] at this
      exact Int.natCast_dvd_natCast.mp h4
    have hld : l ∣ d := by rw [hd]; exact Nat.dvd_gcd hlN hlq
    have hpow : l ^ (e + 1 + 1) ∣ N * d ^ (k + 1) := by
      rw [pow_succ]
      exact mul_dvd_mul hle (hld.trans (dvd_pow_self d (Nat.succ_ne_zero k)))
    have htot : l ^ (e + 1) ∣ Nat.totient (N * d ^ (k + 1)) := by
      have := Nat.totient_dvd_of_dvd hpow
      rw [Nat.totient_prime_pow_succ hl'] at this
      exact (dvd_mul_right _ _).trans this
    obtain ⟨c, hc⟩ := htot
    rw [hc]
    exact dvd_gs_pow l (e + 1) p c hpl
  · -- p - 1 is a unit modulo l ^ e
    have hco : Nat.Coprime (p - 1) (l ^ (e + 1)) :=
      Nat.Coprime.pow_right (e + 1) ((Nat.Prime.coprime_iff_not_dvd hl').mpr hA).symm
    have hu : IsUnit ((p : ZMod (l ^ (e + 1))) - 1) := by
      have := (ZMod.unitOfCoprime (p - 1) hco).isUnit
      simpa [ZMod.coe_unitOfCoprime, Nat.cast_sub hp1] using this
    have htd : Nat.totient (l ^ (e + 1)) ∣ Nat.totient (N * d ^ (k + 1)) :=
      Nat.totient_dvd_of_dvd (hle.trans (dvd_mul_right N _))
    have hpe : (p : ZMod (l ^ (e + 1))) ^ Nat.totient (N * d ^ (k + 1)) = 1 := by
      obtain ⟨c, hc⟩ := htd
      have h := Nat.ModEq.pow_totient (Nat.Coprime.pow_right (e + 1) hcop)
      have h' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
      push_cast at h'
      rw [hc, pow_mul, h', one_pow]
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    have hg := geom_sum_mul (p : ZMod (l ^ (e + 1))) (Nat.totient (N * d ^ (k + 1)))
    rw [hpe, sub_self] at hg
    exact (IsUnit.mul_left_eq_zero hu).mp hg
