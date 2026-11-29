import OMAStatements.S_oeis_a304490
import Mathlib

open PowerSeries

namespace OMA.P

lemma rule' (a : ℕ → ℕ) (hr : ∀ n : ℕ, 6 < n → a n = a (n - a (n - 2)) + a (n - a (n - 4)))
    (n p q vp vq s t ws wt : ℕ) (hn : 6 < n) (hp : n - 2 = p) (hq : n - 4 = q)
    (ap : a p = vp) (aq : a q = vq) (hs : n - vp = s) (ht : n - vq = t)
    (as' : a s = ws) (at' : a t = wt) : a n = ws + wt := by
  rw [hr n hn, hp, hq, ap, aq, hs, ht, as', at']

lemma a7 (a : ℕ → ℕ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h2 : a 2 = 1) (h3 : a 3 = 1) (h4 : a 4 = 5) (h5 : a 5 = 6) (h6 : a 6 = 4) (hr : ∀ n : ℕ, 6 < n → a n = a (n - a (n - 2)) + a (n - a (n - 4))) : a 7 = 5 := by
  have h := rule' a hr 7 5 3 6 1 1 6 1 4 (by norm_num) rfl rfl h5 h3 rfl rfl h1 h6
  omega

lemma blk (a : ℕ → ℕ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h2 : a 2 = 1) (h3 : a 3 = 1) (h4 : a 4 = 5) (h5 : a 5 = 6) (h6 : a 6 = 4) (hr : ∀ n : ℕ, 6 < n → a n = a (n - a (n - 2)) + a (n - a (n - 4))) : ∀ k : ℕ, a (6 * k + 8) = 6 * k + 6 ∧ a (6 * k + 9) = 6 * k + 6 ∧ a (6 * k + 10) = 6 * k + 9 ∧ a (6 * k + 11) = 6 * k + 10 ∧ a (6 * k + 12) = 5 ∧ a (6 * k + 13) = 6 := by
  have b7 := a7 a h0 h1 h2 h3 h4 h5 h6 hr
  intro k
  induction k with
  | zero =>
    have b8 : a 8 = 6 := by
      have h := rule' a hr 8 6 4 4 5 4 3 5 1 (by norm_num) rfl rfl h6 h4 rfl rfl h4 h3
      omega
    have b9 : a 9 = 6 := by
      have h := rule' a hr 9 7 5 5 6 4 3 5 1 (by norm_num) rfl rfl b7 h5 rfl rfl h4 h3
      omega
    have b10 : a 10 = 9 := by
      have h := rule' a hr 10 8 6 6 4 4 6 5 4 (by norm_num) rfl rfl b8 h6 rfl rfl h4 h6
      omega
    have b11 : a 11 = 10 := by
      have h := rule' a hr 11 9 7 6 5 5 6 6 4 (by norm_num) rfl rfl b9 b7 rfl rfl h5 h6
      omega
    have b12 : a 12 = 5 := by
      have h := rule' a hr 12 10 8 9 6 3 6 1 4 (by norm_num) rfl rfl b10 b8 rfl rfl h3 h6
      omega
    have b13 : a 13 = 6 := by
      have h := rule' a hr 13 11 9 10 6 3 7 1 5 (by norm_num) rfl rfl b11 b9 rfl rfl h3 b7
      omega
    exact ⟨b8, b9, b10, b11, b12, b13⟩
  | succ k ih =>
    obtain ⟨c8, c9, c10, c11, c12, c13⟩ := ih
    have c14 : a (6 * k + 14) = (6 * k + 12) := by
      have h := rule' a hr (6 * k + 14) (6 * k + 12) (6 * k + 10) 5 (6 * k + 9) (6 * k + 9) 5 (6 * k + 6) 6 (by omega) (by omega) (by omega) c12 c10 (by omega) (by omega) c9 h5
      omega
    have c15 : a (6 * k + 15) = (6 * k + 12) := by
      have h := rule' a hr (6 * k + 15) (6 * k + 13) (6 * k + 11) 6 (6 * k + 10) (6 * k + 9) 5 (6 * k + 6) 6 (by omega) (by omega) (by omega) c13 c11 (by omega) (by omega) c9 h5
      omega
    have c16 : a (6 * k + 16) = (6 * k + 15) := by
      have h := rule' a hr (6 * k + 16) (6 * k + 14) (6 * k + 12) (6 * k + 12) 5 4 (6 * k + 11) 5 (6 * k + 10) (by omega) (by omega) (by omega) c14 c12 (by omega) (by omega) h4 c11
      omega
    have c17 : a (6 * k + 17) = (6 * k + 16) := by
      have h := rule' a hr (6 * k + 17) (6 * k + 15) (6 * k + 13) (6 * k + 12) 6 5 (6 * k + 11) 6 (6 * k + 10) (by omega) (by omega) (by omega) c15 c13 (by omega) (by omega) h5 c11
      omega
    have c18 : a (6 * k + 18) = 5 := by
      have h := rule' a hr (6 * k + 18) (6 * k + 16) (6 * k + 14) (6 * k + 15) (6 * k + 12) 3 6 1 4 (by omega) (by omega) (by omega) c16 c14 (by omega) (by omega) h3 h6
      omega
    have c19 : a (6 * k + 19) = 6 := by
      have h := rule' a hr (6 * k + 19) (6 * k + 17) (6 * k + 15) (6 * k + 16) (6 * k + 12) 3 7 1 5 (by omega) (by omega) (by omega) c17 c15 (by omega) (by omega) h3 b7
      omega
    exact ⟨by rw [show 6 * (k + 1) + 8 = 6 * k + 14 from by ring, c14]; ring, by rw [show 6 * (k + 1) + 9 = 6 * k + 15 from by ring, c15]; ring, by rw [show 6 * (k + 1) + 10 = 6 * k + 16 from by ring, c16]; ring, by rw [show 6 * (k + 1) + 11 = 6 * k + 17 from by ring, c17]; ring, by rw [show 6 * (k + 1) + 12 = 6 * k + 18 from by ring, c18], by rw [show 6 * (k + 1) + 13 = 6 * k + 19 from by ring, c19]⟩

set_option maxHeartbeats 1600000 in
lemma rec (a : ℕ → ℕ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h2 : a 2 = 1) (h3 : a 3 = 1) (h4 : a 4 = 5) (h5 : a 5 = 6) (h6 : a 6 = 4) (hr : ∀ n : ℕ, 6 < n → a n = a (n - a (n - 2)) + a (n - a (n - 4))) (m : ℕ) : (a (m + 18) : ℤ) = 2 * (a (m + 17) : ℤ) - 3 * a (m + 16) + 4 * a (m + 15) - 5 * a (m + 14) + 6 * a (m + 13) - 5 * a (m + 12) + 4 * a (m + 11) - 3 * a (m + 10) + 2 * a (m + 9) - a (m + 8) := by
  obtain ⟨J, hm⟩ : ∃ J, m = 6 * J + 0 ∨ m = 6 * J + 1 ∨ m = 6 * J + 2 ∨ m = 6 * J + 3 ∨ m = 6 * J + 4 ∨ m = 6 * J + 5 :=
    ⟨m / 6, by omega⟩
  rcases hm with hm | hm | hm | hm | hm | hm
  · subst hm
    have v0 : a (6 * J + 0 + 8) = 6 * J + 6 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr J).1
      rw [show 6 * J + 0 + 8 = 6 * J + 8 from by ring, h]
    have v1 : a (6 * J + 0 + 9) = 6 * J + 6 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr J).2.1
      rw [show 6 * J + 0 + 9 = 6 * J + 9 from by ring, h]
    have v2 : a (6 * J + 0 + 10) = 6 * J + 9 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr J).2.2.1
      rw [show 6 * J + 0 + 10 = 6 * J + 10 from by ring, h]
    have v3 : a (6 * J + 0 + 11) = 6 * J + 10 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr J).2.2.2.1
      rw [show 6 * J + 0 + 11 = 6 * J + 11 from by ring, h]
    have v4 : a (6 * J + 0 + 12) = 5 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr J).2.2.2.2.1
      rw [show 6 * J + 0 + 12 = 6 * J + 12 from by ring, h]
    have v5 : a (6 * J + 0 + 13) = 6 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr J).2.2.2.2.2
      rw [show 6 * J + 0 + 13 = 6 * J + 13 from by ring, h]
    have v6 : a (6 * J + 0 + 14) = 6 * J + 12 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 1)).1
      rw [show 6 * J + 0 + 14 = 6 * (J + 1) + 8 from by ring, h]
      ring
    have v7 : a (6 * J + 0 + 15) = 6 * J + 12 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 1)).2.1
      rw [show 6 * J + 0 + 15 = 6 * (J + 1) + 9 from by ring, h]
      ring
    have v8 : a (6 * J + 0 + 16) = 6 * J + 15 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 1)).2.2.1
      rw [show 6 * J + 0 + 16 = 6 * (J + 1) + 10 from by ring, h]
      ring
    have v9 : a (6 * J + 0 + 17) = 6 * J + 16 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 1)).2.2.2.1
      rw [show 6 * J + 0 + 17 = 6 * (J + 1) + 11 from by ring, h]
      ring
    have v10 : a (6 * J + 0 + 18) = 5 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 1)).2.2.2.2.1
      rw [show 6 * J + 0 + 18 = 6 * (J + 1) + 12 from by ring, h]
    rw [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10]
    push_cast
    ring
  · subst hm
    have v0 : a (6 * J + 1 + 8) = 6 * J + 6 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr J).2.1
      rw [show 6 * J + 1 + 8 = 6 * J + 9 from by ring, h]
    have v1 : a (6 * J + 1 + 9) = 6 * J + 9 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr J).2.2.1
      rw [show 6 * J + 1 + 9 = 6 * J + 10 from by ring, h]
    have v2 : a (6 * J + 1 + 10) = 6 * J + 10 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr J).2.2.2.1
      rw [show 6 * J + 1 + 10 = 6 * J + 11 from by ring, h]
    have v3 : a (6 * J + 1 + 11) = 5 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr J).2.2.2.2.1
      rw [show 6 * J + 1 + 11 = 6 * J + 12 from by ring, h]
    have v4 : a (6 * J + 1 + 12) = 6 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr J).2.2.2.2.2
      rw [show 6 * J + 1 + 12 = 6 * J + 13 from by ring, h]
    have v5 : a (6 * J + 1 + 13) = 6 * J + 12 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 1)).1
      rw [show 6 * J + 1 + 13 = 6 * (J + 1) + 8 from by ring, h]
      ring
    have v6 : a (6 * J + 1 + 14) = 6 * J + 12 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 1)).2.1
      rw [show 6 * J + 1 + 14 = 6 * (J + 1) + 9 from by ring, h]
      ring
    have v7 : a (6 * J + 1 + 15) = 6 * J + 15 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 1)).2.2.1
      rw [show 6 * J + 1 + 15 = 6 * (J + 1) + 10 from by ring, h]
      ring
    have v8 : a (6 * J + 1 + 16) = 6 * J + 16 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 1)).2.2.2.1
      rw [show 6 * J + 1 + 16 = 6 * (J + 1) + 11 from by ring, h]
      ring
    have v9 : a (6 * J + 1 + 17) = 5 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 1)).2.2.2.2.1
      rw [show 6 * J + 1 + 17 = 6 * (J + 1) + 12 from by ring, h]
    have v10 : a (6 * J + 1 + 18) = 6 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 1)).2.2.2.2.2
      rw [show 6 * J + 1 + 18 = 6 * (J + 1) + 13 from by ring, h]
    rw [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10]
    push_cast
    ring
  · subst hm
    have v0 : a (6 * J + 2 + 8) = 6 * J + 9 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr J).2.2.1
      rw [show 6 * J + 2 + 8 = 6 * J + 10 from by ring, h]
    have v1 : a (6 * J + 2 + 9) = 6 * J + 10 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr J).2.2.2.1
      rw [show 6 * J + 2 + 9 = 6 * J + 11 from by ring, h]
    have v2 : a (6 * J + 2 + 10) = 5 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr J).2.2.2.2.1
      rw [show 6 * J + 2 + 10 = 6 * J + 12 from by ring, h]
    have v3 : a (6 * J + 2 + 11) = 6 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr J).2.2.2.2.2
      rw [show 6 * J + 2 + 11 = 6 * J + 13 from by ring, h]
    have v4 : a (6 * J + 2 + 12) = 6 * J + 12 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 1)).1
      rw [show 6 * J + 2 + 12 = 6 * (J + 1) + 8 from by ring, h]
      ring
    have v5 : a (6 * J + 2 + 13) = 6 * J + 12 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 1)).2.1
      rw [show 6 * J + 2 + 13 = 6 * (J + 1) + 9 from by ring, h]
      ring
    have v6 : a (6 * J + 2 + 14) = 6 * J + 15 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 1)).2.2.1
      rw [show 6 * J + 2 + 14 = 6 * (J + 1) + 10 from by ring, h]
      ring
    have v7 : a (6 * J + 2 + 15) = 6 * J + 16 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 1)).2.2.2.1
      rw [show 6 * J + 2 + 15 = 6 * (J + 1) + 11 from by ring, h]
      ring
    have v8 : a (6 * J + 2 + 16) = 5 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 1)).2.2.2.2.1
      rw [show 6 * J + 2 + 16 = 6 * (J + 1) + 12 from by ring, h]
    have v9 : a (6 * J + 2 + 17) = 6 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 1)).2.2.2.2.2
      rw [show 6 * J + 2 + 17 = 6 * (J + 1) + 13 from by ring, h]
    have v10 : a (6 * J + 2 + 18) = 6 * J + 18 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 2)).1
      rw [show 6 * J + 2 + 18 = 6 * (J + 2) + 8 from by ring, h]
      ring
    rw [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10]
    push_cast
    ring
  · subst hm
    have v0 : a (6 * J + 3 + 8) = 6 * J + 10 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr J).2.2.2.1
      rw [show 6 * J + 3 + 8 = 6 * J + 11 from by ring, h]
    have v1 : a (6 * J + 3 + 9) = 5 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr J).2.2.2.2.1
      rw [show 6 * J + 3 + 9 = 6 * J + 12 from by ring, h]
    have v2 : a (6 * J + 3 + 10) = 6 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr J).2.2.2.2.2
      rw [show 6 * J + 3 + 10 = 6 * J + 13 from by ring, h]
    have v3 : a (6 * J + 3 + 11) = 6 * J + 12 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 1)).1
      rw [show 6 * J + 3 + 11 = 6 * (J + 1) + 8 from by ring, h]
      ring
    have v4 : a (6 * J + 3 + 12) = 6 * J + 12 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 1)).2.1
      rw [show 6 * J + 3 + 12 = 6 * (J + 1) + 9 from by ring, h]
      ring
    have v5 : a (6 * J + 3 + 13) = 6 * J + 15 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 1)).2.2.1
      rw [show 6 * J + 3 + 13 = 6 * (J + 1) + 10 from by ring, h]
      ring
    have v6 : a (6 * J + 3 + 14) = 6 * J + 16 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 1)).2.2.2.1
      rw [show 6 * J + 3 + 14 = 6 * (J + 1) + 11 from by ring, h]
      ring
    have v7 : a (6 * J + 3 + 15) = 5 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 1)).2.2.2.2.1
      rw [show 6 * J + 3 + 15 = 6 * (J + 1) + 12 from by ring, h]
    have v8 : a (6 * J + 3 + 16) = 6 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 1)).2.2.2.2.2
      rw [show 6 * J + 3 + 16 = 6 * (J + 1) + 13 from by ring, h]
    have v9 : a (6 * J + 3 + 17) = 6 * J + 18 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 2)).1
      rw [show 6 * J + 3 + 17 = 6 * (J + 2) + 8 from by ring, h]
      ring
    have v10 : a (6 * J + 3 + 18) = 6 * J + 18 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 2)).2.1
      rw [show 6 * J + 3 + 18 = 6 * (J + 2) + 9 from by ring, h]
      ring
    rw [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10]
    push_cast
    ring
  · subst hm
    have v0 : a (6 * J + 4 + 8) = 5 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr J).2.2.2.2.1
      rw [show 6 * J + 4 + 8 = 6 * J + 12 from by ring, h]
    have v1 : a (6 * J + 4 + 9) = 6 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr J).2.2.2.2.2
      rw [show 6 * J + 4 + 9 = 6 * J + 13 from by ring, h]
    have v2 : a (6 * J + 4 + 10) = 6 * J + 12 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 1)).1
      rw [show 6 * J + 4 + 10 = 6 * (J + 1) + 8 from by ring, h]
      ring
    have v3 : a (6 * J + 4 + 11) = 6 * J + 12 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 1)).2.1
      rw [show 6 * J + 4 + 11 = 6 * (J + 1) + 9 from by ring, h]
      ring
    have v4 : a (6 * J + 4 + 12) = 6 * J + 15 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 1)).2.2.1
      rw [show 6 * J + 4 + 12 = 6 * (J + 1) + 10 from by ring, h]
      ring
    have v5 : a (6 * J + 4 + 13) = 6 * J + 16 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 1)).2.2.2.1
      rw [show 6 * J + 4 + 13 = 6 * (J + 1) + 11 from by ring, h]
      ring
    have v6 : a (6 * J + 4 + 14) = 5 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 1)).2.2.2.2.1
      rw [show 6 * J + 4 + 14 = 6 * (J + 1) + 12 from by ring, h]
    have v7 : a (6 * J + 4 + 15) = 6 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 1)).2.2.2.2.2
      rw [show 6 * J + 4 + 15 = 6 * (J + 1) + 13 from by ring, h]
    have v8 : a (6 * J + 4 + 16) = 6 * J + 18 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 2)).1
      rw [show 6 * J + 4 + 16 = 6 * (J + 2) + 8 from by ring, h]
      ring
    have v9 : a (6 * J + 4 + 17) = 6 * J + 18 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 2)).2.1
      rw [show 6 * J + 4 + 17 = 6 * (J + 2) + 9 from by ring, h]
      ring
    have v10 : a (6 * J + 4 + 18) = 6 * J + 21 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 2)).2.2.1
      rw [show 6 * J + 4 + 18 = 6 * (J + 2) + 10 from by ring, h]
      ring
    rw [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10]
    push_cast
    ring
  · subst hm
    have v0 : a (6 * J + 5 + 8) = 6 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr J).2.2.2.2.2
      rw [show 6 * J + 5 + 8 = 6 * J + 13 from by ring, h]
    have v1 : a (6 * J + 5 + 9) = 6 * J + 12 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 1)).1
      rw [show 6 * J + 5 + 9 = 6 * (J + 1) + 8 from by ring, h]
      ring
    have v2 : a (6 * J + 5 + 10) = 6 * J + 12 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 1)).2.1
      rw [show 6 * J + 5 + 10 = 6 * (J + 1) + 9 from by ring, h]
      ring
    have v3 : a (6 * J + 5 + 11) = 6 * J + 15 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 1)).2.2.1
      rw [show 6 * J + 5 + 11 = 6 * (J + 1) + 10 from by ring, h]
      ring
    have v4 : a (6 * J + 5 + 12) = 6 * J + 16 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 1)).2.2.2.1
      rw [show 6 * J + 5 + 12 = 6 * (J + 1) + 11 from by ring, h]
      ring
    have v5 : a (6 * J + 5 + 13) = 5 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 1)).2.2.2.2.1
      rw [show 6 * J + 5 + 13 = 6 * (J + 1) + 12 from by ring, h]
    have v6 : a (6 * J + 5 + 14) = 6 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 1)).2.2.2.2.2
      rw [show 6 * J + 5 + 14 = 6 * (J + 1) + 13 from by ring, h]
    have v7 : a (6 * J + 5 + 15) = 6 * J + 18 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 2)).1
      rw [show 6 * J + 5 + 15 = 6 * (J + 2) + 8 from by ring, h]
      ring
    have v8 : a (6 * J + 5 + 16) = 6 * J + 18 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 2)).2.1
      rw [show 6 * J + 5 + 16 = 6 * (J + 2) + 9 from by ring, h]
      ring
    have v9 : a (6 * J + 5 + 17) = 6 * J + 21 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 2)).2.2.1
      rw [show 6 * J + 5 + 17 = 6 * (J + 2) + 10 from by ring, h]
      ring
    have v10 : a (6 * J + 5 + 18) = 6 * J + 22 := by
      have h := (blk a h0 h1 h2 h3 h4 h5 h6 hr (J + 2)).2.2.2.1
      rw [show 6 * J + 5 + 18 = 6 * (J + 2) + 11 from by ring, h]
      ring
    rw [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10]
    push_cast
    ring

lemma H1 (v : ℕ → ℤ) (d m : ℕ) (h : m < d) : coeff m (X ^ d * mk v) = 0 := by
  rw [coeff_X_pow_mul', if_neg (by omega)]

lemma H3 (v : ℕ → ℤ) (d m k : ℕ) (h : m = k + d) : coeff m (X ^ d * mk v) = v k := by
  subst h
  rw [coeff_X_pow_mul, coeff_mk]

lemma c2 : (C (2 : ℤ) : ℤ⟦X⟧) = 2 := map_ofNat C 2
lemma c3 : (C (3 : ℤ) : ℤ⟦X⟧) = 3 := map_ofNat C 3
lemma c4 : (C (4 : ℤ) : ℤ⟦X⟧) = 4 := map_ofNat C 4
lemma c5 : (C (5 : ℤ) : ℤ⟦X⟧) = 5 := map_ofNat C 5
lemma c6 : (C (6 : ℤ) : ℤ⟦X⟧) = 6 := map_ofNat C 6

set_option maxHeartbeats 3200000 in
lemma gf (a : ℕ → ℕ) (h0 : a 0 = 0) (h1 : a 1 = 1) (h2 : a 2 = 1) (h3 : a 3 = 1) (h4 : a 4 = 5) (h5 : a 5 = 6) (h6 : a 6 = 4) (hr : ∀ n : ℕ, 6 < n → a n = a (n - a (n - 2)) + a (n - a (n - 4))) (u : ℕ → ℤ) (hu : ∀ n, u n = (a n : ℤ)) :
    (1 - X) ^ 2 * (1 - X + X ^ 2) ^ 2 * (1 + X + X ^ 2) ^ 2 * mk u =
      (X * (1 - X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 5 - X ^ 6 + 4 * X ^ 7 - 3 * X ^ 8 + X ^ 9 -
        X ^ 10 - 2 * X ^ 11 + 2 * X ^ 12 - X ^ 13 + X ^ 14 + X ^ 15 - X ^ 16) : PowerSeries ℤ) := by
  have e : (1 - X) ^ 2 * (1 - X + X ^ 2) ^ 2 * (1 + X + X ^ 2) ^ 2 * mk u
      = mk u - C 2 * (X ^ 1 * mk u) + C 3 * (X ^ 2 * mk u) - C 4 * (X ^ 3 * mk u) + C 5 * (X ^ 4 * mk u) - C 6 * (X ^ 5 * mk u) + C 5 * (X ^ 6 * mk u) - C 4 * (X ^ 7 * mk u) + C 3 * (X ^ 8 * mk u) - C 2 * (X ^ 9 * mk u) + (X ^ 10 * mk u) := by
    rw [c2, c3, c4, c5, c6]
    ring
  have e' : (X * (1 - X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 5 - X ^ 6 + 4 * X ^ 7 - 3 * X ^ 8 + X ^ 9 -
        X ^ 10 - 2 * X ^ 11 + 2 * X ^ 12 - X ^ 13 + X ^ 14 + X ^ 15 - X ^ 16) : PowerSeries ℤ)
      = X ^ 1 - X ^ 2 + C 2 * X ^ 3 + C 2 * X ^ 4 + C 2 * X ^ 6 - X ^ 7 + C 4 * X ^ 8 - C 3 * X ^ 9 + X ^ 10 - X ^ 11 - C 2 * X ^ 12 + C 2 * X ^ 13 - X ^ 14 + X ^ 15 + X ^ 16 - X ^ 17 := by
    rw [c2, c3, c4]
    ring
  rw [e, e']
  have w0 : a 0 = 0 := h0
  have w1 : a 1 = 1 := h1
  have w2 : a 2 = 1 := h2
  have w3 : a 3 = 1 := h3
  have w4 : a 4 = 5 := h4
  have w5 : a 5 = 6 := h5
  have w6 : a 6 = 4 := h6
  have w7 : a 7 = 5 := a7 a h0 h1 h2 h3 h4 h5 h6 hr
  have w8 : a 8 = 6 := (blk a h0 h1 h2 h3 h4 h5 h6 hr 0).1
  have w9 : a 9 = 6 := (blk a h0 h1 h2 h3 h4 h5 h6 hr 0).2.1
  have w10 : a 10 = 9 := (blk a h0 h1 h2 h3 h4 h5 h6 hr 0).2.2.1
  have w11 : a 11 = 10 := (blk a h0 h1 h2 h3 h4 h5 h6 hr 0).2.2.2.1
  have w12 : a 12 = 5 := (blk a h0 h1 h2 h3 h4 h5 h6 hr 0).2.2.2.2.1
  have w13 : a 13 = 6 := (blk a h0 h1 h2 h3 h4 h5 h6 hr 0).2.2.2.2.2
  have w14 : a 14 = 12 := (blk a h0 h1 h2 h3 h4 h5 h6 hr 1).1
  have w15 : a 15 = 12 := (blk a h0 h1 h2 h3 h4 h5 h6 hr 1).2.1
  have w16 : a 16 = 15 := (blk a h0 h1 h2 h3 h4 h5 h6 hr 1).2.2.1
  have w17 : a 17 = 16 := (blk a h0 h1 h2 h3 h4 h5 h6 hr 1).2.2.2.1
  have q0 : u 0 = 0 := by rw [hu, w0]; norm_num
  have q1 : u 1 = 1 := by rw [hu, w1]; norm_num
  have q2 : u 2 = 1 := by rw [hu, w2]; norm_num
  have q3 : u 3 = 1 := by rw [hu, w3]; norm_num
  have q4 : u 4 = 5 := by rw [hu, w4]; norm_num
  have q5 : u 5 = 6 := by rw [hu, w5]; norm_num
  have q6 : u 6 = 4 := by rw [hu, w6]; norm_num
  have q7 : u 7 = 5 := by rw [hu, w7]; norm_num
  have q8 : u 8 = 6 := by rw [hu, w8]; norm_num
  have q9 : u 9 = 6 := by rw [hu, w9]; norm_num
  have q10 : u 10 = 9 := by rw [hu, w10]; norm_num
  have q11 : u 11 = 10 := by rw [hu, w11]; norm_num
  have q12 : u 12 = 5 := by rw [hu, w12]; norm_num
  have q13 : u 13 = 6 := by rw [hu, w13]; norm_num
  have q14 : u 14 = 12 := by rw [hu, w14]; norm_num
  have q15 : u 15 = 12 := by rw [hu, w15]; norm_num
  have q16 : u 16 = 15 := by rw [hu, w16]; norm_num
  have q17 : u 17 = 16 := by rw [hu, w17]; norm_num
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mk, coeff_X_pow]
  rcases Nat.lt_or_ge n 18 with h | h
  · interval_cases n
    · rw [H1 _ 1 0 (by norm_num), H1 _ 2 0 (by norm_num), H1 _ 3 0 (by norm_num), H1 _ 4 0 (by norm_num), H1 _ 5 0 (by norm_num), H1 _ 6 0 (by norm_num), H1 _ 7 0 (by norm_num), H1 _ 8 0 (by norm_num), H1 _ 9 0 (by norm_num), H1 _ 10 0 (by norm_num)]
      simp only [q0]
      norm_num
    · rw [H3 _ 1 1 0 rfl, H1 _ 2 1 (by norm_num), H1 _ 3 1 (by norm_num), H1 _ 4 1 (by norm_num), H1 _ 5 1 (by norm_num), H1 _ 6 1 (by norm_num), H1 _ 7 1 (by norm_num), H1 _ 8 1 (by norm_num), H1 _ 9 1 (by norm_num), H1 _ 10 1 (by norm_num)]
      simp only [q0, q1]
      norm_num
    · rw [H3 _ 1 2 1 rfl, H3 _ 2 2 0 rfl, H1 _ 3 2 (by norm_num), H1 _ 4 2 (by norm_num), H1 _ 5 2 (by norm_num), H1 _ 6 2 (by norm_num), H1 _ 7 2 (by norm_num), H1 _ 8 2 (by norm_num), H1 _ 9 2 (by norm_num), H1 _ 10 2 (by norm_num)]
      simp only [q0, q1, q2]
      norm_num
    · rw [H3 _ 1 3 2 rfl, H3 _ 2 3 1 rfl, H3 _ 3 3 0 rfl, H1 _ 4 3 (by norm_num), H1 _ 5 3 (by norm_num), H1 _ 6 3 (by norm_num), H1 _ 7 3 (by norm_num), H1 _ 8 3 (by norm_num), H1 _ 9 3 (by norm_num), H1 _ 10 3 (by norm_num)]
      simp only [q0, q1, q2, q3]
      norm_num
    · rw [H3 _ 1 4 3 rfl, H3 _ 2 4 2 rfl, H3 _ 3 4 1 rfl, H3 _ 4 4 0 rfl, H1 _ 5 4 (by norm_num), H1 _ 6 4 (by norm_num), H1 _ 7 4 (by norm_num), H1 _ 8 4 (by norm_num), H1 _ 9 4 (by norm_num), H1 _ 10 4 (by norm_num)]
      simp only [q0, q1, q2, q3, q4]
      norm_num
    · rw [H3 _ 1 5 4 rfl, H3 _ 2 5 3 rfl, H3 _ 3 5 2 rfl, H3 _ 4 5 1 rfl, H3 _ 5 5 0 rfl, H1 _ 6 5 (by norm_num), H1 _ 7 5 (by norm_num), H1 _ 8 5 (by norm_num), H1 _ 9 5 (by norm_num), H1 _ 10 5 (by norm_num)]
      simp only [q0, q1, q2, q3, q4, q5]
      norm_num
    · rw [H3 _ 1 6 5 rfl, H3 _ 2 6 4 rfl, H3 _ 3 6 3 rfl, H3 _ 4 6 2 rfl, H3 _ 5 6 1 rfl, H3 _ 6 6 0 rfl, H1 _ 7 6 (by norm_num), H1 _ 8 6 (by norm_num), H1 _ 9 6 (by norm_num), H1 _ 10 6 (by norm_num)]
      simp only [q0, q1, q2, q3, q4, q5, q6]
      norm_num
    · rw [H3 _ 1 7 6 rfl, H3 _ 2 7 5 rfl, H3 _ 3 7 4 rfl, H3 _ 4 7 3 rfl, H3 _ 5 7 2 rfl, H3 _ 6 7 1 rfl, H3 _ 7 7 0 rfl, H1 _ 8 7 (by norm_num), H1 _ 9 7 (by norm_num), H1 _ 10 7 (by norm_num)]
      simp only [q0, q1, q2, q3, q4, q5, q6, q7]
      norm_num
    · rw [H3 _ 1 8 7 rfl, H3 _ 2 8 6 rfl, H3 _ 3 8 5 rfl, H3 _ 4 8 4 rfl, H3 _ 5 8 3 rfl, H3 _ 6 8 2 rfl, H3 _ 7 8 1 rfl, H3 _ 8 8 0 rfl, H1 _ 9 8 (by norm_num), H1 _ 10 8 (by norm_num)]
      simp only [q0, q1, q2, q3, q4, q5, q6, q7, q8]
      norm_num
    · rw [H3 _ 1 9 8 rfl, H3 _ 2 9 7 rfl, H3 _ 3 9 6 rfl, H3 _ 4 9 5 rfl, H3 _ 5 9 4 rfl, H3 _ 6 9 3 rfl, H3 _ 7 9 2 rfl, H3 _ 8 9 1 rfl, H3 _ 9 9 0 rfl, H1 _ 10 9 (by norm_num)]
      simp only [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9]
      norm_num
    · rw [H3 _ 1 10 9 rfl, H3 _ 2 10 8 rfl, H3 _ 3 10 7 rfl, H3 _ 4 10 6 rfl, H3 _ 5 10 5 rfl, H3 _ 6 10 4 rfl, H3 _ 7 10 3 rfl, H3 _ 8 10 2 rfl, H3 _ 9 10 1 rfl, H3 _ 10 10 0 rfl]
      simp only [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10]
      norm_num
    · rw [H3 _ 1 11 10 rfl, H3 _ 2 11 9 rfl, H3 _ 3 11 8 rfl, H3 _ 4 11 7 rfl, H3 _ 5 11 6 rfl, H3 _ 6 11 5 rfl, H3 _ 7 11 4 rfl, H3 _ 8 11 3 rfl, H3 _ 9 11 2 rfl, H3 _ 10 11 1 rfl]
      simp only [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11]
      norm_num
    · rw [H3 _ 1 12 11 rfl, H3 _ 2 12 10 rfl, H3 _ 3 12 9 rfl, H3 _ 4 12 8 rfl, H3 _ 5 12 7 rfl, H3 _ 6 12 6 rfl, H3 _ 7 12 5 rfl, H3 _ 8 12 4 rfl, H3 _ 9 12 3 rfl, H3 _ 10 12 2 rfl]
      simp only [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12]
      norm_num
    · rw [H3 _ 1 13 12 rfl, H3 _ 2 13 11 rfl, H3 _ 3 13 10 rfl, H3 _ 4 13 9 rfl, H3 _ 5 13 8 rfl, H3 _ 6 13 7 rfl, H3 _ 7 13 6 rfl, H3 _ 8 13 5 rfl, H3 _ 9 13 4 rfl, H3 _ 10 13 3 rfl]
      simp only [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13]
      norm_num
    · rw [H3 _ 1 14 13 rfl, H3 _ 2 14 12 rfl, H3 _ 3 14 11 rfl, H3 _ 4 14 10 rfl, H3 _ 5 14 9 rfl, H3 _ 6 14 8 rfl, H3 _ 7 14 7 rfl, H3 _ 8 14 6 rfl, H3 _ 9 14 5 rfl, H3 _ 10 14 4 rfl]
      simp only [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14]
      norm_num
    · rw [H3 _ 1 15 14 rfl, H3 _ 2 15 13 rfl, H3 _ 3 15 12 rfl, H3 _ 4 15 11 rfl, H3 _ 5 15 10 rfl, H3 _ 6 15 9 rfl, H3 _ 7 15 8 rfl, H3 _ 8 15 7 rfl, H3 _ 9 15 6 rfl, H3 _ 10 15 5 rfl]
      simp only [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15]
      norm_num
    · rw [H3 _ 1 16 15 rfl, H3 _ 2 16 14 rfl, H3 _ 3 16 13 rfl, H3 _ 4 16 12 rfl, H3 _ 5 16 11 rfl, H3 _ 6 16 10 rfl, H3 _ 7 16 9 rfl, H3 _ 8 16 8 rfl, H3 _ 9 16 7 rfl, H3 _ 10 16 6 rfl]
      simp only [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
      norm_num
    · rw [H3 _ 1 17 16 rfl, H3 _ 2 17 15 rfl, H3 _ 3 17 14 rfl, H3 _ 4 17 13 rfl, H3 _ 5 17 12 rfl, H3 _ 6 17 11 rfl, H3 _ 7 17 10 rfl, H3 _ 8 17 9 rfl, H3 _ 9 17 8 rfl, H3 _ 10 17 7 rfl]
      simp only [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]
      norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 18 := ⟨n - 18, by omega⟩
    have r := rec a h0 h1 h2 h3 h4 h5 h6 hr m
    rw [H3 _ 1 (m + 18) (m + 17) rfl, H3 _ 2 (m + 18) (m + 16) rfl, H3 _ 3 (m + 18) (m + 15) rfl, H3 _ 4 (m + 18) (m + 14) rfl, H3 _ 5 (m + 18) (m + 13) rfl, H3 _ 6 (m + 18) (m + 12) rfl, H3 _ 7 (m + 18) (m + 11) rfl, H3 _ 8 (m + 18) (m + 10) rfl, H3 _ 9 (m + 18) (m + 9) rfl, H3 _ 10 (m + 18) (m + 8) rfl]
    simp only [hu, show ¬ (m + 18 = 1) from by omega, show ¬ (m + 18 = 2) from by omega, show ¬ (m + 18 = 3) from by omega, show ¬ (m + 18 = 4) from by omega, show ¬ (m + 18 = 6) from by omega, show ¬ (m + 18 = 7) from by omega, show ¬ (m + 18 = 8) from by omega, show ¬ (m + 18 = 9) from by omega, show ¬ (m + 18 = 10) from by omega, show ¬ (m + 18 = 11) from by omega, show ¬ (m + 18 = 12) from by omega, show ¬ (m + 18 = 13) from by omega, show ¬ (m + 18 = 14) from by omega, show ¬ (m + 18 = 15) from by omega, show ¬ (m + 18 = 16) from by omega, show ¬ (m + 18 = 17) from by omega, if_false]
    linarith

end OMA.P

theorem OMA.solution : type_of% @OMA.S_oeis_a304490.main := by
  intro a h0 h1 h2 h3 h4 h5 h6 hr
  refine ⟨?_, OMA.P.gf a h0 h1 h2 h3 h4 h5 h6 hr _ (fun _ => rfl)⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 18 := ⟨n - 18, by omega⟩
  have h := OMA.P.rec a h0 h1 h2 h3 h4 h5 h6 hr m
  have t1 : m + 18 - 1 = m + 17 := by omega
  have t2 : m + 18 - 2 = m + 16 := by omega
  have t3 : m + 18 - 3 = m + 15 := by omega
  have t4 : m + 18 - 4 = m + 14 := by omega
  have t5 : m + 18 - 5 = m + 13 := by omega
  have t6 : m + 18 - 6 = m + 12 := by omega
  have t7 : m + 18 - 7 = m + 11 := by omega
  have t8 : m + 18 - 8 = m + 10 := by omega
  have t9 : m + 18 - 9 = m + 9 := by omega
  have t10 : m + 18 - 10 = m + 8 := by omega
  rw [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10]
  exact h
