import OMAStatements.S_oeis_a386829
import Mathlib

namespace OMA.T386829

open Finset OMA.S_oeis_a386829

/-- Shifting a factorial. -/
lemma fsh (E : ℕ) : ∀ j : ℕ, ((E + j).factorial : ℚ)
    = (∏ i ∈ Finset.range j, ((E : ℚ) + (i : ℚ) + 1)) * (E.factorial : ℚ)
  | 0 => by simp
  | j + 1 => by
    rw [show E + (j + 1) = (E + j) + 1 from rfl, Nat.factorial_succ, Finset.prod_range_succ]
    push_cast
    rw [fsh E j]
    ring

/-- The summand in factorial form, as a function of k and t = n - k. -/
noncomputable def Φ (k t : ℕ) : ℚ :=
  (3 : ℚ) ^ k * (2 : ℚ) ^ t * ((2 * k + 2 * t + 1).factorial : ℚ)
    / (((k).factorial : ℚ) * ((k + 2 * t + 1).factorial : ℚ)) * ((k + 2 * t).factorial : ℚ)
    / (((t).factorial : ℚ) * ((k + t).factorial : ℚ))

/-- The summand of the sequence. -/
def F (n k : ℕ) : ℤ :=
  (3 : ℤ) ^ k * (2 : ℤ) ^ (n - k) * ((2 * n + 1).choose k : ℤ) * ((2 * n - k).choose (n - k) : ℤ)

lemma a_eq (n : ℕ) : a n = ∑ k ∈ Finset.range (n + 1), F n k := by
  unfold a
  apply Finset.sum_congr rfl
  intro k _
  unfold F
  ring

lemma F_eq (k t : ℕ) : (F (k + t) k : ℚ) = Φ k t := by
  have h1 : ((2 * (k + t) + 1).choose k : ℚ)
      = ((2 * k + 2 * t + 1).factorial : ℚ) / ((k.factorial : ℚ) * ((k + 2 * t + 1).factorial : ℚ)) := by
    rw [Nat.cast_choose ℚ (by omega : k ≤ 2 * (k + t) + 1)]
    rw [show 2 * (k + t) + 1 - k = k + 2 * t + 1 from by omega,
      show 2 * (k + t) + 1 = 2 * k + 2 * t + 1 from by ring]
  have h2 : ((2 * (k + t) - k).choose (k + t - k) : ℚ)
      = ((k + 2 * t).factorial : ℚ) / ((t.factorial : ℚ) * ((k + t).factorial : ℚ)) := by
    rw [Nat.add_sub_cancel_left, show 2 * (k + t) - k = k + 2 * t from by omega]
    rw [Nat.cast_choose ℚ (by omega : t ≤ k + 2 * t)]
    rw [show k + 2 * t - t = k + t from by omega]
  unfold F Φ
  push_cast
  rw [h1, h2, Nat.add_sub_cancel_left]
  ring


set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
/-- The certificate, as a rational function of x = m and y = k (with n = m + 2). -/
noncomputable def Rc (x y : ℚ) : ℚ :=
  (-(200 : ℚ) * x ^ (4 : ℕ) * y + (372 : ℚ) * x ^ (3 : ℕ) * y ^ (2 : ℕ) - (1408 : ℚ) * x ^ (3 : ℕ)
      * y - (258 : ℚ) * x ^ (2 : ℕ) * y ^ (3 : ℕ) + (2008 : ℚ) * x ^ (2 : ℕ) * y ^ (2 : ℕ) -
      (3686 : ℚ) * x ^ (2 : ℕ) * y + (79 : ℚ) * x * y ^ (4 : ℕ) - (952 : ℚ) * x * y ^ (3 : ℕ) +
      (3609 : ℚ) * x * y ^ (2 : ℕ) - (4292 : ℚ) * x * y - (9 : ℚ) * y ^ (5 : ℕ) + (150 : ℚ) * y
      ^ (4 : ℕ) - (883 : ℚ) * y ^ (3 : ℕ) + (2190 : ℚ) * y ^ (2 : ℕ) - (1904 : ℚ) * y)
    / (4 * (2 * x + 5) * (2 * x - y + 4) * (2 * x - y + 3) * (2 * x - y + 2))

/-- The telescoping term. -/
noncomputable def Gf (m k : ℕ) : ℚ := Rc m k * Φ k (m + 2 - k)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma RcA (k t : ℕ) : Rc ((k + t : ℕ) : ℚ) ((k + 1 : ℕ) : ℚ)
    = (-(16 : ℚ) * (k : ℚ) ^ (5 : ℕ) - (121 : ℚ) * (k : ℚ) ^ (4 : ℕ) * (t : ℚ) - (161 : ℚ) * (k : ℚ) ^
      (4 : ℕ) - (342 : ℚ) * (k : ℚ) ^ (3 : ℕ) * (t : ℚ) ^ (2 : ℕ) - (960 : ℚ) * (k : ℚ) ^ (3 :
      ℕ) * (t : ℚ) - (626 : ℚ) * (k : ℚ) ^ (3 : ℕ) - (428 : ℚ) * (k : ℚ) ^ (2 : ℕ) * (t : ℚ) ^
      (3 : ℕ) - (1958 : ℚ) * (k : ℚ) ^ (2 : ℕ) * (t : ℚ) ^ (2 : ℕ) - (2769 : ℚ) * (k : ℚ) ^ (2 :
      ℕ) * (t : ℚ) - (1199 : ℚ) * (k : ℚ) ^ (2 : ℕ) - (200 : ℚ) * (k : ℚ) * (t : ℚ) ^ (4 : ℕ) -
      (1464 : ℚ) * (k : ℚ) * (t : ℚ) ^ (3 : ℕ) - (3552 : ℚ) * (k : ℚ) * (t : ℚ) ^ (2 : ℕ) -
      (3486 : ℚ) * (k : ℚ) * (t : ℚ) - (1174 : ℚ) * (k : ℚ) - (200 : ℚ) * (t : ℚ) ^ (4 : ℕ) -
      (1036 : ℚ) * (t : ℚ) ^ (3 : ℕ) - (1936 : ℚ) * (t : ℚ) ^ (2 : ℕ) - (1556 : ℚ) * (t : ℚ) -
      (456 : ℚ))
      / (4 * (2 * (k : ℚ) + 2 * (t : ℚ) + 5) * ((k : ℚ) + 2 * (t : ℚ) + 3) * ((k : ℚ) + 2 * (t : ℚ) + 2) * ((k : ℚ) + 2 * (t : ℚ) + 1)) := by
  have e : (4 * (2 * ((k + t : ℕ) : ℚ) + 5) * (2 * ((k + t : ℕ) : ℚ) - ((k + 1 : ℕ) : ℚ) + 4) * (2 * ((k + t : ℕ) : ℚ) - ((k + 1 : ℕ) : ℚ) + 3) * (2 * ((k + t : ℕ) : ℚ) - ((k + 1 : ℕ) : ℚ) + 2) : ℚ) = 4 * (2 * (k : ℚ) + 2 * (t : ℚ) + 5) * ((k : ℚ) + 2 * (t : ℚ) + 3) * ((k : ℚ) + 2 * (t : ℚ) + 2) * ((k : ℚ) + 2 * (t : ℚ) + 1) := by
    push_cast
    ring
  have hpos : (4 * (2 * (k : ℚ) + 2 * (t : ℚ) + 5) * ((k : ℚ) + 2 * (t : ℚ) + 3) * ((k : ℚ) + 2 * (t : ℚ) + 2) * ((k : ℚ) + 2 * (t : ℚ) + 1) : ℚ) ≠ 0 := by positivity
  have horig : (4 * (2 * ((k + t : ℕ) : ℚ) + 5) * (2 * ((k + t : ℕ) : ℚ) - ((k + 1 : ℕ) : ℚ) + 4) * (2 * ((k + t : ℕ) : ℚ) - ((k + 1 : ℕ) : ℚ) + 3) * (2 * ((k + t : ℕ) : ℚ) - ((k + 1 : ℕ) : ℚ) + 2) : ℚ) ≠ 0 := by
    rw [e]
    exact hpos
  unfold Rc
  rw [div_eq_div_iff horig hpos]
  push_cast
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma RcB (k t : ℕ) : Rc ((k + t : ℕ) : ℚ) ((k : ℕ) : ℚ)
    = (-(16 : ℚ) * (k : ℚ) ^ (5 : ℕ) - (121 : ℚ) * (k : ℚ) ^ (4 : ℕ) * (t : ℚ) - (202 : ℚ) * (k : ℚ) ^
      (4 : ℕ) - (342 : ℚ) * (k : ℚ) ^ (3 : ℕ) * (t : ℚ) ^ (2 : ℕ) - (1160 : ℚ) * (k : ℚ) ^ (3 :
      ℕ) * (t : ℚ) - (960 : ℚ) * (k : ℚ) ^ (3 : ℕ) - (428 : ℚ) * (k : ℚ) ^ (2 : ℕ) * (t : ℚ) ^
      (3 : ℕ) - (2216 : ℚ) * (k : ℚ) ^ (2 : ℕ) * (t : ℚ) ^ (2 : ℕ) - (3763 : ℚ) * (k : ℚ) ^ (2 :
      ℕ) * (t : ℚ) - (2102 : ℚ) * (k : ℚ) ^ (2 : ℕ) - (200 : ℚ) * (k : ℚ) * (t : ℚ) ^ (4 : ℕ) -
      (1408 : ℚ) * (k : ℚ) * (t : ℚ) ^ (3 : ℕ) - (3686 : ℚ) * (k : ℚ) * (t : ℚ) ^ (2 : ℕ) -
      (4292 : ℚ) * (k : ℚ) * (t : ℚ) - (1904 : ℚ) * (k : ℚ))
      / (4 * (2 * (k : ℚ) + 2 * (t : ℚ) + 5) * ((k : ℚ) + 2 * (t : ℚ) + 4) * ((k : ℚ) + 2 * (t : ℚ) + 3) * ((k : ℚ) + 2 * (t : ℚ) + 2)) := by
  have e : (4 * (2 * ((k + t : ℕ) : ℚ) + 5) * (2 * ((k + t : ℕ) : ℚ) - ((k : ℕ) : ℚ) + 4) * (2 * ((k + t : ℕ) : ℚ) - ((k : ℕ) : ℚ) + 3) * (2 * ((k + t : ℕ) : ℚ) - ((k : ℕ) : ℚ) + 2) : ℚ) = 4 * (2 * (k : ℚ) + 2 * (t : ℚ) + 5) * ((k : ℚ) + 2 * (t : ℚ) + 4) * ((k : ℚ) + 2 * (t : ℚ) + 3) * ((k : ℚ) + 2 * (t : ℚ) + 2) := by
    push_cast
    ring
  have hpos : (4 * (2 * (k : ℚ) + 2 * (t : ℚ) + 5) * ((k : ℚ) + 2 * (t : ℚ) + 4) * ((k : ℚ) + 2 * (t : ℚ) + 3) * ((k : ℚ) + 2 * (t : ℚ) + 2) : ℚ) ≠ 0 := by positivity
  have horig : (4 * (2 * ((k + t : ℕ) : ℚ) + 5) * (2 * ((k + t : ℕ) : ℚ) - ((k : ℕ) : ℚ) + 4) * (2 * ((k + t : ℕ) : ℚ) - ((k : ℕ) : ℚ) + 3) * (2 * ((k + t : ℕ) : ℚ) - ((k : ℕ) : ℚ) + 2) : ℚ) ≠ 0 := by
    rw [e]
    exact hpos
  unfold Rc
  rw [div_eq_div_iff horig hpos]
  push_cast
  ring

lemma interior_phi0 (k t : ℕ) : Φ (k) (t)
    = (3 : ℚ) ^ (k) * (2 : ℚ) ^ (t) * ((2 * k + 2 * t + 1).factorial : ℚ)
      / (((k).factorial : ℚ) * ((k + 2 * t + 1).factorial : ℚ)) * ((k + 2 * t).factorial : ℚ)
      / (((t).factorial : ℚ) * ((k + t).factorial : ℚ)) := by
  unfold Φ
  rfl

lemma interior_phi1 (k t : ℕ) : Φ (k) (t + 1)
    = (3 : ℚ) ^ (k) * (2 : ℚ) ^ (t + 1) * ((2 * k + 2 * t + 1 + 2).factorial : ℚ)
      / (((k).factorial : ℚ) * ((k + 2 * t + 3).factorial : ℚ)) * ((k + 2 * t + 2).factorial : ℚ)
      / (((t + 1).factorial : ℚ) * ((k + t + 1).factorial : ℚ)) := by
  unfold Φ
  have e0 : 2 * k + 2 * (t + 1) + 1 = 2 * k + 2 * t + 1 + 2 := by ring
  have e1 : k + 2 * (t + 1) + 1 = k + 2 * t + 3 := by ring
  have e2 : k + 2 * (t + 1) = k + 2 * t + 2 := by ring
  have e3 : k + (t + 1) = k + t + 1 := by ring
  try rw [e0]
  try rw [e1]
  try rw [e2]
  try rw [e3]

lemma interior_phi2 (k t : ℕ) : Φ (k) (t + 2)
    = (3 : ℚ) ^ (k) * (2 : ℚ) ^ (t + 2) * ((2 * k + 2 * t + 1 + 4).factorial : ℚ)
      / (((k).factorial : ℚ) * ((k + 2 * t + 5).factorial : ℚ)) * ((k + 2 * t + 4).factorial : ℚ)
      / (((t + 2).factorial : ℚ) * ((k + t + 2).factorial : ℚ)) := by
  unfold Φ
  have e0 : 2 * k + 2 * (t + 2) + 1 = 2 * k + 2 * t + 1 + 4 := by ring
  have e1 : k + 2 * (t + 2) + 1 = k + 2 * t + 5 := by ring
  have e2 : k + 2 * (t + 2) = k + 2 * t + 4 := by ring
  have e3 : k + (t + 2) = k + t + 2 := by ring
  try rw [e0]
  try rw [e1]
  try rw [e2]
  try rw [e3]

lemma interior_phi3 (k t : ℕ) : Φ (k + 1) (t + 1)
    = (3 : ℚ) ^ (k + 1) * (2 : ℚ) ^ (t + 1) * ((2 * k + 2 * t + 1 + 4).factorial : ℚ)
      / (((k + 1).factorial : ℚ) * ((k + 2 * t + 4).factorial : ℚ)) * ((k + 2 * t + 3).factorial : ℚ)
      / (((t + 1).factorial : ℚ) * ((k + t + 2).factorial : ℚ)) := by
  unfold Φ
  have e0 : 2 * (k + 1) + 2 * (t + 1) + 1 = 2 * k + 2 * t + 1 + 4 := by ring
  have e1 : (k + 1) + 2 * (t + 1) + 1 = k + 2 * t + 4 := by ring
  have e2 : (k + 1) + 2 * (t + 1) = k + 2 * t + 3 := by ring
  have e3 : (k + 1) + (t + 1) = k + t + 2 := by ring
  try rw [e0]
  try rw [e1]
  try rw [e2]
  try rw [e3]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma interior (k t : ℕ) :
    (-180 * (k : ℚ) - 180 * (t : ℚ) - 270) * Φ (k) (t) + (-31 * (k : ℚ) - 31 * (t : ℚ) - 42) * Φ (k)
      (t + 1) + (2 * (k : ℚ) + 2 * (t : ℚ) + 4) * Φ (k) (t + 2)
    = (-(16 : ℚ) * (k : ℚ) ^ (5 : ℕ) - (121 : ℚ) * (k : ℚ) ^ (4 : ℕ) * (t : ℚ) - (161 : ℚ) * (k : ℚ) ^
      (4 : ℕ) - (342 : ℚ) * (k : ℚ) ^ (3 : ℕ) * (t : ℚ) ^ (2 : ℕ) - (960 : ℚ) * (k : ℚ) ^ (3 :
      ℕ) * (t : ℚ) - (626 : ℚ) * (k : ℚ) ^ (3 : ℕ) - (428 : ℚ) * (k : ℚ) ^ (2 : ℕ) * (t : ℚ) ^
      (3 : ℕ) - (1958 : ℚ) * (k : ℚ) ^ (2 : ℕ) * (t : ℚ) ^ (2 : ℕ) - (2769 : ℚ) * (k : ℚ) ^ (2 :
      ℕ) * (t : ℚ) - (1199 : ℚ) * (k : ℚ) ^ (2 : ℕ) - (200 : ℚ) * (k : ℚ) * (t : ℚ) ^ (4 : ℕ) -
      (1464 : ℚ) * (k : ℚ) * (t : ℚ) ^ (3 : ℕ) - (3552 : ℚ) * (k : ℚ) * (t : ℚ) ^ (2 : ℕ) -
      (3486 : ℚ) * (k : ℚ) * (t : ℚ) - (1174 : ℚ) * (k : ℚ) - (200 : ℚ) * (t : ℚ) ^ (4 : ℕ) -
      (1036 : ℚ) * (t : ℚ) ^ (3 : ℕ) - (1936 : ℚ) * (t : ℚ) ^ (2 : ℕ) - (1556 : ℚ) * (t : ℚ) -
      (456 : ℚ))
      / (4 * (2 * (k : ℚ) + 2 * (t : ℚ) + 5) * ((k : ℚ) + 2 * (t : ℚ) + 3) * ((k : ℚ) + 2 * (t : ℚ) + 2) * ((k : ℚ) + 2 * (t : ℚ) + 1)) * Φ (k + 1) (t + 1)
      - (-(16 : ℚ) * (k : ℚ) ^ (5 : ℕ) - (121 : ℚ) * (k : ℚ) ^ (4 : ℕ) * (t : ℚ) - (202 : ℚ) * (k : ℚ) ^
      (4 : ℕ) - (342 : ℚ) * (k : ℚ) ^ (3 : ℕ) * (t : ℚ) ^ (2 : ℕ) - (1160 : ℚ) * (k : ℚ) ^ (3 :
      ℕ) * (t : ℚ) - (960 : ℚ) * (k : ℚ) ^ (3 : ℕ) - (428 : ℚ) * (k : ℚ) ^ (2 : ℕ) * (t : ℚ) ^
      (3 : ℕ) - (2216 : ℚ) * (k : ℚ) ^ (2 : ℕ) * (t : ℚ) ^ (2 : ℕ) - (3763 : ℚ) * (k : ℚ) ^ (2 :
      ℕ) * (t : ℚ) - (2102 : ℚ) * (k : ℚ) ^ (2 : ℕ) - (200 : ℚ) * (k : ℚ) * (t : ℚ) ^ (4 : ℕ) -
      (1408 : ℚ) * (k : ℚ) * (t : ℚ) ^ (3 : ℕ) - (3686 : ℚ) * (k : ℚ) * (t : ℚ) ^ (2 : ℕ) -
      (4292 : ℚ) * (k : ℚ) * (t : ℚ) - (1904 : ℚ) * (k : ℚ))
      / (4 * (2 * (k : ℚ) + 2 * (t : ℚ) + 5) * ((k : ℚ) + 2 * (t : ℚ) + 4) * ((k : ℚ) + 2 * (t : ℚ) + 3) * ((k : ℚ) + 2 * (t : ℚ) + 2)) * Φ (k) (t + 2) := by
  have g0 : (((2 * k + 2 * t + 1) + 2).factorial : ℚ) = (((2 * k + 2 * t + 1 : ℕ) : ℚ) + 2) * (((2 * k + 2 * t + 1 : ℕ) : ℚ) + 1) * (((2 * k + 2 * t + 1).factorial : ℕ) : ℚ) := by
    rw [fsh (2 * k + 2 * t + 1) 2]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    push_cast
    ring
  have g1 : (((2 * k + 2 * t + 1) + 4).factorial : ℚ) = (((2 * k + 2 * t + 1 : ℕ) : ℚ) + 4) * (((2 * k + 2 * t + 1 : ℕ) : ℚ) + 3) * (((2 * k + 2 * t + 1 : ℕ) : ℚ) + 2) * (((2 * k + 2 * t + 1 : ℕ) : ℚ) + 1) * (((2 * k + 2 * t + 1).factorial : ℕ) : ℚ) := by
    rw [fsh (2 * k + 2 * t + 1) 4]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    push_cast
    ring
  have g2 : (((k) + 1).factorial : ℚ) = (((k : ℕ) : ℚ) + 1) * (((k).factorial : ℕ) : ℚ) := by
    rw [fsh (k) 1]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    push_cast
    ring
  have g3 : (((k + 2 * t) + 1).factorial : ℚ) = (((k + 2 * t : ℕ) : ℚ) + 1) * (((k + 2 * t).factorial : ℕ) : ℚ) := by
    rw [fsh (k + 2 * t) 1]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    push_cast
    ring
  have g4 : (((k + 2 * t) + 2).factorial : ℚ) = (((k + 2 * t : ℕ) : ℚ) + 2) * (((k + 2 * t : ℕ) : ℚ) + 1) * (((k + 2 * t).factorial : ℕ) : ℚ) := by
    rw [fsh (k + 2 * t) 2]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    push_cast
    ring
  have g5 : (((k + 2 * t) + 3).factorial : ℚ) = (((k + 2 * t : ℕ) : ℚ) + 3) * (((k + 2 * t : ℕ) : ℚ) + 2) * (((k + 2 * t : ℕ) : ℚ) + 1) * (((k + 2 * t).factorial : ℕ) : ℚ) := by
    rw [fsh (k + 2 * t) 3]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    push_cast
    ring
  have g6 : (((k + 2 * t) + 4).factorial : ℚ) = (((k + 2 * t : ℕ) : ℚ) + 4) * (((k + 2 * t : ℕ) : ℚ) + 3) * (((k + 2 * t : ℕ) : ℚ) + 2) * (((k + 2 * t : ℕ) : ℚ) + 1) * (((k + 2 * t).factorial : ℕ) : ℚ) := by
    rw [fsh (k + 2 * t) 4]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    push_cast
    ring
  have g7 : (((k + 2 * t) + 5).factorial : ℚ) = (((k + 2 * t : ℕ) : ℚ) + 5) * (((k + 2 * t : ℕ) : ℚ) + 4) * (((k + 2 * t : ℕ) : ℚ) + 3) * (((k + 2 * t : ℕ) : ℚ) + 2) * (((k + 2 * t : ℕ) : ℚ) + 1) * (((k + 2 * t).factorial : ℕ) : ℚ) := by
    rw [fsh (k + 2 * t) 5]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    push_cast
    ring
  have g8 : (((k + t) + 1).factorial : ℚ) = (((k + t : ℕ) : ℚ) + 1) * (((k + t).factorial : ℕ) : ℚ) := by
    rw [fsh (k + t) 1]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    push_cast
    ring
  have g9 : (((k + t) + 2).factorial : ℚ) = (((k + t : ℕ) : ℚ) + 2) * (((k + t : ℕ) : ℚ) + 1) * (((k + t).factorial : ℕ) : ℚ) := by
    rw [fsh (k + t) 2]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    push_cast
    ring
  have g10 : (((t) + 1).factorial : ℚ) = (((t : ℕ) : ℚ) + 1) * (((t).factorial : ℕ) : ℚ) := by
    rw [fsh (t) 1]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    push_cast
    ring
  have g11 : (((t) + 2).factorial : ℚ) = (((t : ℕ) : ℚ) + 2) * (((t : ℕ) : ℚ) + 1) * (((t).factorial : ℕ) : ℚ) := by
    rw [fsh (t) 2]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    push_cast
    ring
  rw [interior_phi0, interior_phi1, interior_phi2, interior_phi3]
  rw [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11]
  have hf0 : (((2 * k + 2 * t + 1).factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf1 : (((k + 2 * t).factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : (((k + t).factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf3 : (((k).factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf4 : (((t).factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast
  field_simp
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma stepv (k t : ℕ) :
    (-180 * (k : ℚ) - 180 * (t : ℚ) - 270) * Φ (k) (t) + (-31 * (k : ℚ) - 31 * (t : ℚ) - 42) * Φ (k)
      (t + 1) + (2 * (k : ℚ) + 2 * (t : ℚ) + 4) * Φ (k) (t + 2)
    = Gf (k + t) (k + 1) - Gf (k + t) (k) := by
  have h := interior k t
  unfold Gf
  rw [show k + t + 2 - (k + 1) = t + 1 from by omega,
    show k + t + 2 - k = t + 2 from by omega]
  rw [RcA k t, RcB k t]
  exact h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma RcM (m : ℕ) : Rc ((m : ℕ) : ℚ) ((m + 1 : ℕ) : ℚ)
    = (-16 * (m : ℚ) ^ 5 - 161 * (m : ℚ) ^ 4 - 626 * (m : ℚ) ^ 3 - 1199 * (m : ℚ) ^ 2 - 1174 * (m : ℚ)
      - 456)
      / (4 * (2 * (m : ℚ) + 5) * ((m : ℚ) + 3) * ((m : ℚ) + 2) * ((m : ℚ) + 1)) := by
  have e : (4 * (2 * ((m : ℕ) : ℚ) + 5) * (2 * ((m : ℕ) : ℚ) - ((m + 1 : ℕ) : ℚ) + 4) * (2 * ((m : ℕ) : ℚ) - ((m + 1 : ℕ) : ℚ) + 3) * (2 * ((m : ℕ) : ℚ) - ((m + 1 : ℕ) : ℚ) + 2) : ℚ) = 4 * (2 * (m : ℚ) + 5) * ((m : ℚ) + 3) * ((m : ℚ) + 2) * ((m : ℚ) + 1) := by
    push_cast
    ring
  have hpos : (4 * (2 * (m : ℚ) + 5) * ((m : ℚ) + 3) * ((m : ℚ) + 2) * ((m : ℚ) + 1) : ℚ) ≠ 0 := by positivity
  have horig : (4 * (2 * ((m : ℕ) : ℚ) + 5) * (2 * ((m : ℕ) : ℚ) - ((m + 1 : ℕ) : ℚ) + 4) * (2 * ((m : ℕ) : ℚ) - ((m + 1 : ℕ) : ℚ) + 3) * (2 * ((m : ℕ) : ℚ) - ((m + 1 : ℕ) : ℚ) + 2) : ℚ) ≠ 0 := by
    rw [e]
    exact hpos
  unfold Rc
  rw [div_eq_div_iff horig hpos]
  push_cast
  ring

lemma boundary_phi0 (m : ℕ) : Φ (m + 1) (1)
    = (3 : ℚ) ^ (m + 1) * (2 : ℚ) ^ (1) * ((2 * m + 3 + 2).factorial : ℚ)
      / (((m + 1).factorial : ℚ) * ((m + 1 + 3).factorial : ℚ)) * ((m + 1 + 2).factorial : ℚ)
      / ((1 : ℚ) * ((m + 1 + 1).factorial : ℚ)) := by
  unfold Φ
  have e0 : 2 * (m + 1) + 2 * 1 + 1 = 2 * m + 3 + 2 := by ring
  have e1 : (m + 1) + 2 * 1 + 1 = m + 1 + 3 := by ring
  have e2 : (m + 1) + 2 * 1 = m + 1 + 2 := by ring
  have e3 : (m + 1) + 1 = m + 1 + 1 := by ring
  try rw [e0]
  try rw [e1]
  try rw [e2]
  try rw [e3]
  try rw [show (1 : ℕ).factorial = 1 from rfl]
  try push_cast
  try ring

lemma boundary_phi1 (m : ℕ) : Φ (m + 1) (0)
    = (3 : ℚ) ^ (m + 1) * (2 : ℚ) ^ (0) * ((2 * m + 3).factorial : ℚ)
      / (((m + 1).factorial : ℚ) * ((m + 1 + 1).factorial : ℚ)) * ((m + 1).factorial : ℚ)
      / ((1 : ℚ) * ((m + 1).factorial : ℚ)) := by
  unfold Φ
  have e0 : 2 * (m + 1) + 2 * 0 + 1 = 2 * m + 3 := by ring
  have e1 : (m + 1) + 2 * 0 + 1 = m + 1 + 1 := by ring
  have e2 : (m + 1) + 2 * 0 = m + 1 := by ring
  have e3 : (m + 1) + 0 = m + 1 := by ring
  try rw [e0]
  try rw [e1]
  try rw [e2]
  try rw [e3]
  try rw [show (0 : ℕ).factorial = 1 from rfl]
  try push_cast
  try ring

lemma boundary_phi2 (m : ℕ) : Φ (m + 2) (0)
    = (3 : ℚ) ^ (m + 2) * (2 : ℚ) ^ (0) * ((2 * m + 3 + 2).factorial : ℚ)
      / (((m + 1 + 1).factorial : ℚ) * ((m + 1 + 2).factorial : ℚ)) * ((m + 1 + 1).factorial : ℚ)
      / ((1 : ℚ) * ((m + 1 + 1).factorial : ℚ)) := by
  unfold Φ
  have e0 : 2 * (m + 2) + 2 * 0 + 1 = 2 * m + 3 + 2 := by ring
  have e1 : (m + 2) + 2 * 0 + 1 = m + 1 + 2 := by ring
  have e2 : (m + 2) + 2 * 0 = m + 1 + 1 := by ring
  have e3 : (m + 2) + 0 = m + 1 + 1 := by ring
  try rw [e0]
  try rw [e1]
  try rw [e2]
  try rw [e3]
  try rw [show (0 : ℕ).factorial = 1 from rfl]
  try push_cast
  try ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma boundary (m : ℕ) :
    (-16 * (m : ℚ) ^ 5 - 161 * (m : ℚ) ^ 4 - 626 * (m : ℚ) ^ 3 - 1199 * (m : ℚ) ^ 2 - 1174 * (m : ℚ)
      - 456)
      / (4 * (2 * (m : ℚ) + 5) * ((m : ℚ) + 3) * ((m : ℚ) + 2) * ((m : ℚ) + 1)) * Φ (m + 1) 1
      + ((-31 * (m : ℚ) - 42) * Φ (m + 1) 0 + (2 * (m : ℚ) + 4) * Φ (m + 1) 1 + (2 * (m : ℚ) + 4) * Φ (m
      + 2) 0) = 0 := by
  have g0 : (((2 * m + 3) + 2).factorial : ℚ) = (((2 * m + 3 : ℕ) : ℚ) + 2) * (((2 * m + 3 : ℕ) : ℚ) + 1) * (((2 * m + 3).factorial : ℕ) : ℚ) := by
    rw [fsh (2 * m + 3) 2]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    push_cast
    ring
  have g1 : (((m + 1) + 1).factorial : ℚ) = (((m + 1 : ℕ) : ℚ) + 1) * (((m + 1).factorial : ℕ) : ℚ) := by
    rw [fsh (m + 1) 1]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    push_cast
    ring
  have g2 : (((m + 1) + 2).factorial : ℚ) = (((m + 1 : ℕ) : ℚ) + 2) * (((m + 1 : ℕ) : ℚ) + 1) * (((m + 1).factorial : ℕ) : ℚ) := by
    rw [fsh (m + 1) 2]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    push_cast
    ring
  have g3 : (((m + 1) + 3).factorial : ℚ) = (((m + 1 : ℕ) : ℚ) + 3) * (((m + 1 : ℕ) : ℚ) + 2) * (((m + 1 : ℕ) : ℚ) + 1) * (((m + 1).factorial : ℕ) : ℚ) := by
    rw [fsh (m + 1) 3]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    push_cast
    ring
  rw [boundary_phi0, boundary_phi1, boundary_phi2]
  rw [g0, g1, g2, g3]
  have hf0 : (((2 * m + 3).factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf1 : (((m + 1).factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast
  field_simp
  ring

lemma split0 (m : ℕ) : ((a m : ℤ) : ℚ)
    = ∑ k ∈ Finset.range (m + 1), Φ k (m - k + 0) := by
  have hmain : ∀ k ∈ Finset.range (m + 1), (F m k : ℚ) = Φ k (m - k + 0) := by
    intro k hk
    have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h := F_eq k (m - k + 0)
    rw [show k + (m - k + 0) = m from by omega] at h
    exact h
  rw [a_eq]
  push_cast
  exact Finset.sum_congr rfl hmain

lemma split1 (m : ℕ) : ((a (m + 1) : ℤ) : ℚ)
    = ∑ k ∈ Finset.range (m + 1), Φ k (m - k + 1) + (Φ (m + 1) 0) := by
  have hmain : ∀ k ∈ Finset.range (m + 1), (F (m + 1) k : ℚ) = Φ k (m - k + 1) := by
    intro k hk
    have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h := F_eq k (m - k + 1)
    rw [show k + (m - k + 1) = m + 1 from by omega] at h
    exact h
  have q1 : (F (m + 1) (m + 1 + 0) : ℚ) = Φ (m + 1) 0 := by
    have h := F_eq (m + 1) 0
    rw [show m + 1 + 0 = m + 1 from by ring] at h
    rw [show m + 1 + 0 = m + 1 from by ring]
    exact h
  rw [a_eq, show m + 1 + 1 = (m + 1) + 1 from by ring, Finset.sum_range_add]
  push_cast
  rw [Finset.sum_congr rfl hmain]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, q1]

lemma split2 (m : ℕ) : ((a (m + 2) : ℤ) : ℚ)
    = ∑ k ∈ Finset.range (m + 1), Φ k (m - k + 2) + (Φ (m + 1) 1 + Φ (m + 2) 0) := by
  have hmain : ∀ k ∈ Finset.range (m + 1), (F (m + 2) k : ℚ) = Φ k (m - k + 2) := by
    intro k hk
    have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h := F_eq k (m - k + 2)
    rw [show k + (m - k + 2) = m + 2 from by omega] at h
    exact h
  have q1 : (F (m + 2) (m + 1 + 0) : ℚ) = Φ (m + 1) 1 := by
    have h := F_eq (m + 1) 1
    rw [show m + 1 + 1 = m + 2 from by ring] at h
    rw [show m + 1 + 0 = m + 1 from by ring]
    exact h
  have q2 : (F (m + 2) (m + 1 + 1) : ℚ) = Φ (m + 2) 0 := by
    have h := F_eq (m + 2) 0
    rw [show m + 2 + 0 = m + 2 from by ring] at h
    rw [show m + 1 + 1 = m + 2 from by ring]
    exact h
  rw [a_eq, show m + 2 + 1 = (m + 1) + 2 from by ring, Finset.sum_range_add]
  push_cast
  rw [Finset.sum_congr rfl hmain]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, q1, q2]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma step (m k : ℕ) (hk : k ≤ m) :
    (-180 * (m : ℚ) - 270) * Φ k (m - k + 0) + (-31 * (m : ℚ) - 42) * Φ k (m - k + 1) + (2 * (m : ℚ)
      + 4) * Φ k (m - k + 2)
    = Gf m (k + 1) - Gf m k := by
  have h := stepv k (m - k)
  rw [show k + (m - k) = m from by omega] at h
  have ec : (((m - k : ℕ) : ℚ)) = (m : ℚ) - (k : ℚ) := by rw [Nat.cast_sub hk]
  try rw [ec] at h
  try simp only [Nat.add_zero]
  linear_combination h


lemma Gf_zero (m : ℕ) : Gf m 0 = 0 := by
  unfold Gf Rc
  simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma main_q (m : ℕ) :
    (-180 * (m : ℚ) - 270) * ((a (m) : ℤ) : ℚ) + (-31 * (m : ℚ) - 42) * ((a (m + 1) : ℤ) : ℚ) + (2 *
      (m : ℚ) + 4) * ((a (m + 2) : ℤ) : ℚ) = 0 := by
  have hsum : ∑ k ∈ Finset.range (m + 1), ((-180 * (m : ℚ) - 270) * Φ k (m - k + 0) + (-31 * (m : ℚ) - 42) * Φ k (m - k + 1) + (2 * (m : ℚ) + 4) * Φ k (m - k + 2))
      = Gf m (m + 1) - Gf m 0 := by
    rw [← Finset.sum_range_sub (Gf m) (m + 1)]
    apply Finset.sum_congr rfl
    intro k hk
    have hs := step m k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    push_cast at hs ⊢
    linear_combination hs
  have hb := boundary m
  have hz := Gf_zero m
  have hG : Gf m (m + 1) = Rc ((m : ℕ) : ℚ) ((m + 1 : ℕ) : ℚ) * Φ (m + 1) 1 := by
    unfold Gf
    rw [show m + 2 - (m + 1) = 1 from by omega]
  have hR := RcM m
  rw [split0, split1, split2]
  have hdist : (-180 * (m : ℚ) - 270) * ∑ k ∈ Finset.range (m + 1), Φ k (m - k + 0) + (-31 * (m : ℚ) - 42) * ∑
      k ∈ Finset.range (m + 1), Φ k (m - k + 1) + (2 * (m : ℚ) + 4) * ∑ k ∈ Finset.range (m +
      1), Φ k (m - k + 2)
      = ∑ k ∈ Finset.range (m + 1), ((-180 * (m : ℚ) - 270) * Φ k (m - k + 0) + (-31 * (m : ℚ) - 42) * Φ k (m - k + 1) + (2 * (m : ℚ) + 4) * Φ k (m - k + 2)) := by
    simp only [Finset.mul_sum, Finset.sum_add_distrib]
  linear_combination hdist + hsum - hz + hG + (Φ (m + 1) 1) * hR + hb

end OMA.T386829

theorem OMA.solution : type_of% @OMA.S_oeis_a386829.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h := OMA.T386829.main_q m
  have t1 : m + 2 - 1 = m + 1 := by omega
  have t2 : m + 2 - 2 = m := by omega
  simp only [t1, t2]
  apply Int.cast_injective (α := ℚ)
  push_cast
  linear_combination h
