import OMAStatements.S_oeis_a068012
import Mathlib

namespace OMA.P068012

open OMA.S_oeis_a068012

/-- The number of subsets of {1, ..., n} whose sum is r mod 6. -/
def c (n : ℕ) (r : ZMod 6) : ℕ :=
  ∑ s ∈ (Finset.Icc 1 n).powerset, if ((∑ i ∈ s, i : ℕ) : ZMod 6) = r then 1 else 0

lemma a_eq_c (n : ℕ) : a n = c n 0 := by
  unfold a c
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro s _
  have h : (∑ i ∈ s, i) % 6 = 0 ↔ ((∑ i ∈ s, i : ℕ) : ZMod 6) = 0 := by
    rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  simp only [h]

lemma c_succ (n : ℕ) (r : ZMod 6) :
    c (n + 1) r = c n r + c n (r - ((n : ZMod 6) + 1)) := by
  unfold c
  have hI : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hn : (n + 1) ∉ Finset.Icc 1 n := by simp
  rw [hI, Finset.sum_powerset_insert hn]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  have hnt : (n + 1) ∉ t := fun h => hn (Finset.mem_powerset.1 ht h)
  rw [Finset.sum_insert hnt]
  have h : (((n + 1 + ∑ i ∈ t, i : ℕ)) : ZMod 6) = r
      ↔ ((∑ i ∈ t, i : ℕ) : ZMod 6) = r - ((n : ZMod 6) + 1) := by
    push_cast
    constructor
    · intro h
      rw [← h]
      ring
    · intro h
      rw [h]
      ring
  simp only [h]

def g0 (r : ZMod 6) : ℤ := if 2 * r = 0 then 2 else -1

def g1 (r : ZMod 6) : ℤ := g0 r + g0 (r - 1)

lemma g0_per : ∀ x : ZMod 6, g0 (x + 3) = g0 x := by decide

lemma g1_per : ∀ x : ZMod 6, g1 (x + 3) = g1 x := by decide

lemma g2_eq : ∀ x : ZMod 6, g1 x + g1 (x - 2) = g0 x := by decide

lemma shift (g : ZMod 6 → ℤ) (hg : ∀ x, g (x + 3) = g x) (r y : ZMod 6) (k : ℕ) :
    g (r - (3 * (k : ZMod 6) + y)) = g (r - y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : r - (3 * ((k + 1 : ℕ) : ZMod 6) + y) + 3 = r - (3 * (k : ZMod 6) + y) := by
      push_cast
      ring
    rw [← hg, e, ih]

lemma step (n : ℕ) (A B : ℤ) (g : ZMod 6 → ℤ)
    (H : ∀ r, 6 * (c n r : ℤ) = A + g r * B) (r : ZMod 6) :
    6 * (c (n + 1) r : ℤ) = 2 * A + (g r + g (r - ((n : ZMod 6) + 1))) * B := by
  rw [c_succ]
  push_cast
  linear_combination H r + H (r - ((n : ZMod 6) + 1))

lemma c3 : ∀ r : ZMod 6, 6 * (c 3 r : ℤ) = 8 ^ 1 + g0 r * 2 ^ 1 := by decide

lemma c2 : c 2 0 = 1 := by decide

lemma lvl1 (k : ℕ) (H : ∀ r, 6 * (c (3 * k) r : ℤ) = 8 ^ k + g0 r * 2 ^ k) (r : ZMod 6) :
    6 * (c (3 * k + 1) r : ℤ) = 2 * 8 ^ k + g1 r * 2 ^ k := by
  have h := step (3 * k) (8 ^ k) (2 ^ k) g0 H r
  have e : r - (((3 * k : ℕ) : ZMod 6) + 1) = r - (3 * (k : ZMod 6) + 1) := by
    push_cast
    ring
  rw [e, shift g0 g0_per r 1 k] at h
  exact h

lemma lvl2 (k : ℕ) (H : ∀ r, 6 * (c (3 * k + 1) r : ℤ) = 2 * 8 ^ k + g1 r * 2 ^ k)
    (r : ZMod 6) : 6 * (c (3 * k + 2) r : ℤ) = 4 * 8 ^ k + g0 r * 2 ^ k := by
  have h := step (3 * k + 1) (2 * 8 ^ k) (2 ^ k) g1 H r
  have e : r - (((3 * k + 1 : ℕ) : ZMod 6) + 1) = r - (3 * (k : ZMod 6) + 2) := by
    push_cast
    ring
  rw [e, shift g1 g1_per r 2 k, g2_eq r] at h
  linarith

lemma lvl3 (k : ℕ) (H : ∀ r, 6 * (c (3 * k + 2) r : ℤ) = 4 * 8 ^ k + g0 r * 2 ^ k)
    (r : ZMod 6) : 6 * (c (3 * (k + 1)) r : ℤ) = 8 ^ (k + 1) + g0 r * 2 ^ (k + 1) := by
  have h := step (3 * k + 2) (4 * 8 ^ k) (2 ^ k) g0 H r
  have e : r - (((3 * k + 2 : ℕ) : ZMod 6) + 1) = r - (3 * (k : ZMod 6) + 3) := by
    push_cast
    ring
  rw [e, shift g0 g0_per r 3 k] at h
  have e3 : g0 (r - 3) = g0 r := by
    have h3 := g0_per (r - 3)
    rw [sub_add_cancel] at h3
    exact h3.symm
  rw [e3] at h
  have e4 : 3 * (k + 1) = 3 * k + 2 + 1 := by ring
  rw [e4, pow_succ, pow_succ]
  linarith

lemma closed (k : ℕ) (hk : 1 ≤ k) :
    ∀ r : ZMod 6, 6 * (c (3 * k) r : ℤ) = 8 ^ k + g0 r * 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => exact c3
  | succ k hk ih => exact lvl3 k (lvl2 k (lvl1 k ih))

lemma g0_zero : g0 0 = 2 := by decide

lemma g1_zero : g1 0 = 1 := by decide

lemma v0 (k : ℕ) (hk : 1 ≤ k) : 6 * (a (3 * k) : ℤ) = 8 ^ k + 2 * 2 ^ k := by
  have h := closed k hk 0
  rw [g0_zero] at h
  rw [a_eq_c]
  exact h

lemma v1 (k : ℕ) (hk : 1 ≤ k) : 6 * (a (3 * k + 1) : ℤ) = 2 * 8 ^ k + 2 ^ k := by
  have h := lvl1 k (closed k hk) 0
  rw [g1_zero] at h
  rw [a_eq_c]
  linarith

lemma v2 (k : ℕ) (hk : 1 ≤ k) : 6 * (a (3 * k + 2) : ℤ) = 4 * 8 ^ k + 2 * 2 ^ k := by
  have h := lvl2 k (lvl1 k (closed k hk)) 0
  rw [g0_zero] at h
  rw [a_eq_c]
  exact h

lemma v3 (k : ℕ) (hk : 1 ≤ k) : 6 * (a (3 * k + 3) : ℤ) = 8 * 8 ^ k + 4 * 2 ^ k := by
  have h := v0 (k + 1) (by omega)
  have e : 3 * (k + 1) = 3 * k + 3 := by ring
  rw [e, pow_succ, pow_succ] at h
  linarith

lemma part1 (n : ℕ) (hn : 2 < n) (h3 : ¬ 3 ∣ (n - 1)) : a n = 2 * a (n - 1) := by
  obtain ⟨q, s, hs, hq⟩ : ∃ q s, s < 3 ∧ n - 1 = 3 * q + s :=
    ⟨(n - 1) / 3, (n - 1) % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  have hs0 : s ≠ 0 := by
    intro h0
    apply h3
    rw [hq, h0]
    exact ⟨q, by ring⟩
  have key : (a n : ℤ) = 2 * (a (n - 1) : ℤ) := by
    interval_cases s
    · exact absurd rfl hs0
    · have e0 : n = 3 * q + 2 := by omega
      have e1 : n - 1 = 3 * q + 1 := by omega
      have hq1 : 1 ≤ q := by omega
      rw [e1, e0]
      have h2 := v2 q hq1
      have h1 := v1 q hq1
      linarith
    · have e0 : n = 3 * q + 3 := by omega
      have e1 : n - 1 = 3 * q + 2 := by omega
      rw [e1, e0]
      rcases Nat.eq_zero_or_pos q with hq0 | hq1
      · subst hq0
        have ha3 : a 3 = 2 := by
          rw [a_eq_c]
          decide
        have ha2 : a 2 = 1 := by
          rw [a_eq_c]
          exact c2
        simp [ha3, ha2]
      · have h3' := v3 q hq1
        have h2 := v2 q hq1
        linarith
  exact_mod_cast key

lemma part2 (k : ℕ) (hk : 1 ≤ k) :
    (a (3 * k + 1) : ℤ) = 2 * (a (3 * k) : ℤ) - 2 ^ (k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h1 := v1 (j + 1) hk
  have h0 := v0 (j + 1) hk
  rw [Nat.add_sub_cancel]
  have e : (2 : ℤ) ^ (j + 1) = 2 * 2 ^ j := by ring
  rw [e] at h1 h0
  linarith

lemma four_pow (k : ℕ) : ∃ m : ℕ, 4 ^ k = 3 * m + 1 := by
  induction k with
  | zero => exact ⟨0, by norm_num⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨4 * m + 1, by rw [pow_succ, hm]; ring⟩

lemma part3 (k r : ℕ) (hk : 1 ≤ k) (hr : r ≤ 2) :
    a (3 * k + 1 + r) = ((2 * 4 ^ k - 2) / 3 + 1) * 2 ^ (k - 1 + r) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m, hm⟩ := four_pow (j + 1)
  have hdiv : (2 * 4 ^ (j + 1) - 2) / 3 = 2 * m := by
    rw [hm]
    omega
  rw [hdiv, Nat.add_sub_cancel]
  have h8 : (8 : ℤ) ^ (j + 1) = (3 * (m : ℤ) + 1) * (2 * 2 ^ j) := by
    have e : (8 : ℤ) ^ (j + 1) = 4 ^ (j + 1) * 2 ^ (j + 1) := by
      rw [← mul_pow]
      norm_num
    have hm' : (4 : ℤ) ^ (j + 1) = 3 * (m : ℤ) + 1 := by exact_mod_cast hm
    rw [e, hm']
    ring
  have e2 : (2 : ℤ) ^ (j + 1) = 2 * 2 ^ j := by ring
  have h1 := v1 (j + 1) hk
  have h2 := v2 (j + 1) hk
  have h3 := v3 (j + 1) hk
  rw [h8, e2] at h1 h2 h3
  have key : (a (3 * (j + 1) + 1 + r) : ℤ) = (2 * (m : ℤ) + 1) * 2 ^ (j + r) := by
    interval_cases r
    · simp only [Nat.add_zero]
      linarith
    · rw [show 3 * (j + 1) + 1 + 1 = 3 * (j + 1) + 2 from by ring, pow_succ]
      linarith
    · rw [show 3 * (j + 1) + 1 + 2 = 3 * (j + 1) + 3 from by ring, pow_succ, pow_succ]
      linarith
  exact_mod_cast key

end OMA.P068012

theorem OMA.solution : type_of% @OMA.S_oeis_a068012.main :=
  ⟨OMA.P068012.part1, OMA.P068012.part2, OMA.P068012.part3⟩
