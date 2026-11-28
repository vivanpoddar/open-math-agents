import OMAStatements.S_oeis_a024220
import Mathlib

namespace OMA.P024220

open OMA.S_oeis_a024220

/-- The first N terms of the arithmetic progression. -/
def T (N : ℕ) : Multiset ℕ := (Multiset.range N).map (fun i => 3 * i + 1)

lemma esymm_cons (c : ℕ) (s : Multiset ℕ) (k : ℕ) :
    (c ::ₘ s).esymm (k + 1) = s.esymm (k + 1) + c * s.esymm k := by
  unfold Multiset.esymm
  rw [Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_map]
  congr 1
  simp only [Function.comp, Multiset.prod_cons]
  rw [Multiset.sum_map_mul_left]

lemma esymm_nil (k : ℕ) : (0 : Multiset ℕ).esymm (k + 1) = 0 := by
  unfold Multiset.esymm
  rw [Multiset.powersetCard_zero_right]
  simp

lemma e_zero (N : ℕ) : (T N).esymm 0 = 1 := by
  simp [Multiset.esymm]

lemma T_succ (N : ℕ) : T (N + 1) = (3 * N + 1) ::ₘ T N := by
  unfold T
  rw [Multiset.range_succ, Multiset.map_cons]

lemma e1_succ (N : ℕ) : (T (N + 1)).esymm 1 = (T N).esymm 1 + (3 * N + 1) := by
  rw [T_succ, esymm_cons, e_zero, mul_one]

lemma e2_succ (N : ℕ) : (T (N + 1)).esymm 2 = (T N).esymm 2 + (3 * N + 1) * (T N).esymm 1 := by
  rw [T_succ, esymm_cons]

lemma e3_succ (N : ℕ) : (T (N + 1)).esymm 3 = (T N).esymm 3 + (3 * N + 1) * (T N).esymm 2 := by
  rw [T_succ, esymm_cons]

lemma closed (N : ℕ) :
    48 * (((T N).esymm 1 : ℕ) : ℤ) = 72 * (N : ℤ) ^ 2 - 24 * (N : ℤ) ∧
    48 * (((T N).esymm 2 : ℕ) : ℤ) = 54 * (N : ℤ) ^ 4 - 108 * (N : ℤ) ^ 3 + 42 * (N : ℤ) ^ 2 + 12 * (N : ℤ) ∧
    48 * (((T N).esymm 3 : ℕ) : ℤ) = 27 * (N : ℤ) ^ 6 - 135 * (N : ℤ) ^ 5 + 207 * (N : ℤ) ^ 4 - 73 * (N : ℤ) ^ 3 - 42 * (N : ℤ) ^ 2 + 16 * (N : ℤ) := by
  induction N with
  | zero =>
    have hT : T 0 = 0 := rfl
    rw [hT, esymm_nil 0, esymm_nil 1, esymm_nil 2]
    simp
  | succ N ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · rw [e1_succ]
      push_cast
      linear_combination h1 + 48 * (3 * (N : ℤ) + 1)
    · rw [e2_succ]
      push_cast
      linear_combination h2 + (3 * (N : ℤ) + 1) * h1
    · rw [e3_succ]
      push_cast
      linear_combination h3 + (3 * (N : ℤ) + 1) * h2

set_option maxRecDepth 20000 in
lemma val1 (q : ℕ) : (a (12 * q + 1) : ℤ) = 7776 * (q : ℤ) ^ 4 + 4752 * (q : ℤ) ^ 3 + 978 * (q : ℤ) ^ 2 + 81 * (q : ℤ) + 2 := by
  have hS : S (12 * q + 1) = T (12 * q + 1 + 2) := rfl
  obtain ⟨h1, h2, h3⟩ := closed (12 * q + 1 + 2)
  have hj := h3
  clear h2 h3
  unfold a
  rw [hS]
  generalize (T (12 * q + 1 + 2)).esymm 1 = A at h1 ⊢ hj
  generalize (T (12 * q + 1 + 2)).esymm 3 = B at hj ⊢
  push_cast at h1 hj ⊢
  have hA : 48 * (A : ℤ) = 10368 * (q : ℤ) ^ 2 + 4896 * (q : ℤ) + 576 := by linear_combination h1
  have hq1 : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
  have hq2 : (0 : ℤ) ≤ (q : ℤ) ^ 2 := pow_nonneg hq1 2
  have hq3 : (0 : ℤ) ≤ (q : ℤ) ^ 3 := pow_nonneg hq1 3
  have hq4 : (0 : ℤ) ≤ (q : ℤ) ^ 4 := pow_nonneg hq1 4
  have hP : (0 : ℤ) < 10368 * (q : ℤ) ^ 2 + 4896 * (q : ℤ) + 576 := by linarith
  have hpos : 0 < (A : ℤ) := by linarith
  have hW : 48 * ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 4752 * (q : ℤ) ^ 3 + 978 * (q : ℤ) ^ 2 + 81 * (q : ℤ) + 2)) = 3456 * (q : ℤ) ^ 2 + 1632 * (q : ℤ) + 192 := by
    linear_combination hj - (7776 * (q : ℤ) ^ 4 + 4752 * (q : ℤ) ^ 3 + 978 * (q : ℤ) ^ 2 + 81 * (q : ℤ) + 2) * h1
  have hV : 48 * ((A : ℤ) - ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 4752 * (q : ℤ) ^ 3 + 978 * (q : ℤ) ^ 2 + 81 * (q : ℤ) + 2))) = 6912 * (q : ℤ) ^ 2 + 3264 * (q : ℤ) + 384 := by
    linear_combination (1 + (7776 * (q : ℤ) ^ 4 + 4752 * (q : ℤ) ^ 3 + 978 * (q : ℤ) ^ 2 + 81 * (q : ℤ) + 2)) * h1 - hj
  have hW0 : (0 : ℤ) ≤ 3456 * (q : ℤ) ^ 2 + 1632 * (q : ℤ) + 192 := by linarith
  have hV0 : (0 : ℤ) < 6912 * (q : ℤ) ^ 2 + 3264 * (q : ℤ) + 384 := by linarith
  exact ((Int.ediv_emod_unique (r := (B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 4752 * (q : ℤ) ^ 3 + 978 * (q : ℤ) ^ 2 + 81 * (q : ℤ) + 2)) (q := 7776 * (q : ℤ) ^ 4 + 4752 * (q : ℤ) ^ 3 + 978 * (q : ℤ) ^ 2 + 81 * (q : ℤ) + 2) hpos).2
    ⟨by ring, by linarith, by linarith⟩).1

set_option maxRecDepth 20000 in
lemma val2 (q : ℕ) : (a (12 * q + 2) : ℤ) = 7776 * (q : ℤ) ^ 4 + 7344 * (q : ℤ) ^ 3 + 2490 * (q : ℤ) ^ 2 + 361 * (q : ℤ) + 19 := by
  have hS : S (12 * q + 2) = T (12 * q + 2 + 2) := rfl
  obtain ⟨h1, h2, h3⟩ := closed (12 * q + 2 + 2)
  have hj := h3
  clear h2 h3
  unfold a
  rw [hS]
  generalize (T (12 * q + 2 + 2)).esymm 1 = A at h1 ⊢ hj
  generalize (T (12 * q + 2 + 2)).esymm 3 = B at hj ⊢
  push_cast at h1 hj ⊢
  have hA : 48 * (A : ℤ) = 10368 * (q : ℤ) ^ 2 + 6624 * (q : ℤ) + 1056 := by linear_combination h1
  have hq1 : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
  have hq2 : (0 : ℤ) ≤ (q : ℤ) ^ 2 := pow_nonneg hq1 2
  have hq3 : (0 : ℤ) ≤ (q : ℤ) ^ 3 := pow_nonneg hq1 3
  have hq4 : (0 : ℤ) ≤ (q : ℤ) ^ 4 := pow_nonneg hq1 4
  have hP : (0 : ℤ) < 10368 * (q : ℤ) ^ 2 + 6624 * (q : ℤ) + 1056 := by linarith
  have hpos : 0 < (A : ℤ) := by linarith
  have hW : 48 * ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 7344 * (q : ℤ) ^ 3 + 2490 * (q : ℤ) ^ 2 + 361 * (q : ℤ) + 19)) = 0 := by
    linear_combination hj - (7776 * (q : ℤ) ^ 4 + 7344 * (q : ℤ) ^ 3 + 2490 * (q : ℤ) ^ 2 + 361 * (q : ℤ) + 19) * h1
  have hV : 48 * ((A : ℤ) - ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 7344 * (q : ℤ) ^ 3 + 2490 * (q : ℤ) ^ 2 + 361 * (q : ℤ) + 19))) = 10368 * (q : ℤ) ^ 2 + 6624 * (q : ℤ) + 1056 := by
    linear_combination (1 + (7776 * (q : ℤ) ^ 4 + 7344 * (q : ℤ) ^ 3 + 2490 * (q : ℤ) ^ 2 + 361 * (q : ℤ) + 19)) * h1 - hj
  have hW0 : (0 : ℤ) ≤ 0 := by linarith
  have hV0 : (0 : ℤ) < 10368 * (q : ℤ) ^ 2 + 6624 * (q : ℤ) + 1056 := by linarith
  exact ((Int.ediv_emod_unique (r := (B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 7344 * (q : ℤ) ^ 3 + 2490 * (q : ℤ) ^ 2 + 361 * (q : ℤ) + 19)) (q := 7776 * (q : ℤ) ^ 4 + 7344 * (q : ℤ) ^ 3 + 2490 * (q : ℤ) ^ 2 + 361 * (q : ℤ) + 19) hpos).2
    ⟨by ring, by linarith, by linarith⟩).1

set_option maxRecDepth 20000 in
lemma val3 (q : ℕ) : (a (12 * q + 3) : ℤ) = 7776 * (q : ℤ) ^ 4 + 9936 * (q : ℤ) ^ 3 + 4650 * (q : ℤ) ^ 2 + 947 * (q : ℤ) + 71 := by
  have hS : S (12 * q + 3) = T (12 * q + 3 + 2) := rfl
  obtain ⟨h1, h2, h3⟩ := closed (12 * q + 3 + 2)
  have hj := h3
  clear h2 h3
  unfold a
  rw [hS]
  generalize (T (12 * q + 3 + 2)).esymm 1 = A at h1 ⊢ hj
  generalize (T (12 * q + 3 + 2)).esymm 3 = B at hj ⊢
  push_cast at h1 hj ⊢
  have hA : 48 * (A : ℤ) = 10368 * (q : ℤ) ^ 2 + 8352 * (q : ℤ) + 1680 := by linear_combination h1
  have hq1 : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
  have hq2 : (0 : ℤ) ≤ (q : ℤ) ^ 2 := pow_nonneg hq1 2
  have hq3 : (0 : ℤ) ≤ (q : ℤ) ^ 3 := pow_nonneg hq1 3
  have hq4 : (0 : ℤ) ≤ (q : ℤ) ^ 4 := pow_nonneg hq1 4
  have hP : (0 : ℤ) < 10368 * (q : ℤ) ^ 2 + 8352 * (q : ℤ) + 1680 := by linarith
  have hpos : 0 < (A : ℤ) := by linarith
  have hW : 48 * ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 9936 * (q : ℤ) ^ 3 + 4650 * (q : ℤ) ^ 2 + 947 * (q : ℤ) + 71)) = 0 := by
    linear_combination hj - (7776 * (q : ℤ) ^ 4 + 9936 * (q : ℤ) ^ 3 + 4650 * (q : ℤ) ^ 2 + 947 * (q : ℤ) + 71) * h1
  have hV : 48 * ((A : ℤ) - ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 9936 * (q : ℤ) ^ 3 + 4650 * (q : ℤ) ^ 2 + 947 * (q : ℤ) + 71))) = 10368 * (q : ℤ) ^ 2 + 8352 * (q : ℤ) + 1680 := by
    linear_combination (1 + (7776 * (q : ℤ) ^ 4 + 9936 * (q : ℤ) ^ 3 + 4650 * (q : ℤ) ^ 2 + 947 * (q : ℤ) + 71)) * h1 - hj
  have hW0 : (0 : ℤ) ≤ 0 := by linarith
  have hV0 : (0 : ℤ) < 10368 * (q : ℤ) ^ 2 + 8352 * (q : ℤ) + 1680 := by linarith
  exact ((Int.ediv_emod_unique (r := (B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 9936 * (q : ℤ) ^ 3 + 4650 * (q : ℤ) ^ 2 + 947 * (q : ℤ) + 71)) (q := 7776 * (q : ℤ) ^ 4 + 9936 * (q : ℤ) ^ 3 + 4650 * (q : ℤ) ^ 2 + 947 * (q : ℤ) + 71) hpos).2
    ⟨by ring, by linarith, by linarith⟩).1

set_option maxRecDepth 20000 in
lemma val4 (q : ℕ) : (a (12 * q + 4) : ℤ) = 7776 * (q : ℤ) ^ 4 + 12528 * (q : ℤ) ^ 3 + 7458 * (q : ℤ) ^ 2 + 1947 * (q : ℤ) + 188 := by
  have hS : S (12 * q + 4) = T (12 * q + 4 + 2) := rfl
  obtain ⟨h1, h2, h3⟩ := closed (12 * q + 4 + 2)
  have hj := h3
  clear h2 h3
  unfold a
  rw [hS]
  generalize (T (12 * q + 4 + 2)).esymm 1 = A at h1 ⊢ hj
  generalize (T (12 * q + 4 + 2)).esymm 3 = B at hj ⊢
  push_cast at h1 hj ⊢
  have hA : 48 * (A : ℤ) = 10368 * (q : ℤ) ^ 2 + 10080 * (q : ℤ) + 2448 := by linear_combination h1
  have hq1 : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
  have hq2 : (0 : ℤ) ≤ (q : ℤ) ^ 2 := pow_nonneg hq1 2
  have hq3 : (0 : ℤ) ≤ (q : ℤ) ^ 3 := pow_nonneg hq1 3
  have hq4 : (0 : ℤ) ≤ (q : ℤ) ^ 4 := pow_nonneg hq1 4
  have hP : (0 : ℤ) < 10368 * (q : ℤ) ^ 2 + 10080 * (q : ℤ) + 2448 := by linarith
  have hpos : 0 < (A : ℤ) := by linarith
  have hW : 48 * ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 12528 * (q : ℤ) ^ 3 + 7458 * (q : ℤ) ^ 2 + 1947 * (q : ℤ) + 188)) = 3456 * (q : ℤ) ^ 2 + 3360 * (q : ℤ) + 816 := by
    linear_combination hj - (7776 * (q : ℤ) ^ 4 + 12528 * (q : ℤ) ^ 3 + 7458 * (q : ℤ) ^ 2 + 1947 * (q : ℤ) + 188) * h1
  have hV : 48 * ((A : ℤ) - ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 12528 * (q : ℤ) ^ 3 + 7458 * (q : ℤ) ^ 2 + 1947 * (q : ℤ) + 188))) = 6912 * (q : ℤ) ^ 2 + 6720 * (q : ℤ) + 1632 := by
    linear_combination (1 + (7776 * (q : ℤ) ^ 4 + 12528 * (q : ℤ) ^ 3 + 7458 * (q : ℤ) ^ 2 + 1947 * (q : ℤ) + 188)) * h1 - hj
  have hW0 : (0 : ℤ) ≤ 3456 * (q : ℤ) ^ 2 + 3360 * (q : ℤ) + 816 := by linarith
  have hV0 : (0 : ℤ) < 6912 * (q : ℤ) ^ 2 + 6720 * (q : ℤ) + 1632 := by linarith
  exact ((Int.ediv_emod_unique (r := (B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 12528 * (q : ℤ) ^ 3 + 7458 * (q : ℤ) ^ 2 + 1947 * (q : ℤ) + 188)) (q := 7776 * (q : ℤ) ^ 4 + 12528 * (q : ℤ) ^ 3 + 7458 * (q : ℤ) ^ 2 + 1947 * (q : ℤ) + 188) hpos).2
    ⟨by ring, by linarith, by linarith⟩).1

set_option maxRecDepth 20000 in
lemma val5 (q : ℕ) : (a (12 * q + 5) : ℤ) = 7776 * (q : ℤ) ^ 4 + 15120 * (q : ℤ) ^ 3 + 10914 * (q : ℤ) ^ 2 + 3469 * (q : ℤ) + 410 := by
  have hS : S (12 * q + 5) = T (12 * q + 5 + 2) := rfl
  obtain ⟨h1, h2, h3⟩ := closed (12 * q + 5 + 2)
  have hj := h3
  clear h2 h3
  unfold a
  rw [hS]
  generalize (T (12 * q + 5 + 2)).esymm 1 = A at h1 ⊢ hj
  generalize (T (12 * q + 5 + 2)).esymm 3 = B at hj ⊢
  push_cast at h1 hj ⊢
  have hA : 48 * (A : ℤ) = 10368 * (q : ℤ) ^ 2 + 11808 * (q : ℤ) + 3360 := by linear_combination h1
  have hq1 : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
  have hq2 : (0 : ℤ) ≤ (q : ℤ) ^ 2 := pow_nonneg hq1 2
  have hq3 : (0 : ℤ) ≤ (q : ℤ) ^ 3 := pow_nonneg hq1 3
  have hq4 : (0 : ℤ) ≤ (q : ℤ) ^ 4 := pow_nonneg hq1 4
  have hP : (0 : ℤ) < 10368 * (q : ℤ) ^ 2 + 11808 * (q : ℤ) + 3360 := by linarith
  have hpos : 0 < (A : ℤ) := by linarith
  have hW : 48 * ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 15120 * (q : ℤ) ^ 3 + 10914 * (q : ℤ) ^ 2 + 3469 * (q : ℤ) + 410)) = 0 := by
    linear_combination hj - (7776 * (q : ℤ) ^ 4 + 15120 * (q : ℤ) ^ 3 + 10914 * (q : ℤ) ^ 2 + 3469 * (q : ℤ) + 410) * h1
  have hV : 48 * ((A : ℤ) - ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 15120 * (q : ℤ) ^ 3 + 10914 * (q : ℤ) ^ 2 + 3469 * (q : ℤ) + 410))) = 10368 * (q : ℤ) ^ 2 + 11808 * (q : ℤ) + 3360 := by
    linear_combination (1 + (7776 * (q : ℤ) ^ 4 + 15120 * (q : ℤ) ^ 3 + 10914 * (q : ℤ) ^ 2 + 3469 * (q : ℤ) + 410)) * h1 - hj
  have hW0 : (0 : ℤ) ≤ 0 := by linarith
  have hV0 : (0 : ℤ) < 10368 * (q : ℤ) ^ 2 + 11808 * (q : ℤ) + 3360 := by linarith
  exact ((Int.ediv_emod_unique (r := (B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 15120 * (q : ℤ) ^ 3 + 10914 * (q : ℤ) ^ 2 + 3469 * (q : ℤ) + 410)) (q := 7776 * (q : ℤ) ^ 4 + 15120 * (q : ℤ) ^ 3 + 10914 * (q : ℤ) ^ 2 + 3469 * (q : ℤ) + 410) hpos).2
    ⟨by ring, by linarith, by linarith⟩).1

set_option maxRecDepth 20000 in
lemma val6 (q : ℕ) : (a (12 * q + 6) : ℤ) = 7776 * (q : ℤ) ^ 4 + 17712 * (q : ℤ) ^ 3 + 15018 * (q : ℤ) ^ 2 + 5621 * (q : ℤ) + 784 := by
  have hS : S (12 * q + 6) = T (12 * q + 6 + 2) := rfl
  obtain ⟨h1, h2, h3⟩ := closed (12 * q + 6 + 2)
  have hj := h3
  clear h2 h3
  unfold a
  rw [hS]
  generalize (T (12 * q + 6 + 2)).esymm 1 = A at h1 ⊢ hj
  generalize (T (12 * q + 6 + 2)).esymm 3 = B at hj ⊢
  push_cast at h1 hj ⊢
  have hA : 48 * (A : ℤ) = 10368 * (q : ℤ) ^ 2 + 13536 * (q : ℤ) + 4416 := by linear_combination h1
  have hq1 : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
  have hq2 : (0 : ℤ) ≤ (q : ℤ) ^ 2 := pow_nonneg hq1 2
  have hq3 : (0 : ℤ) ≤ (q : ℤ) ^ 3 := pow_nonneg hq1 3
  have hq4 : (0 : ℤ) ≤ (q : ℤ) ^ 4 := pow_nonneg hq1 4
  have hP : (0 : ℤ) < 10368 * (q : ℤ) ^ 2 + 13536 * (q : ℤ) + 4416 := by linarith
  have hpos : 0 < (A : ℤ) := by linarith
  have hW : 48 * ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 17712 * (q : ℤ) ^ 3 + 15018 * (q : ℤ) ^ 2 + 5621 * (q : ℤ) + 784)) = 0 := by
    linear_combination hj - (7776 * (q : ℤ) ^ 4 + 17712 * (q : ℤ) ^ 3 + 15018 * (q : ℤ) ^ 2 + 5621 * (q : ℤ) + 784) * h1
  have hV : 48 * ((A : ℤ) - ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 17712 * (q : ℤ) ^ 3 + 15018 * (q : ℤ) ^ 2 + 5621 * (q : ℤ) + 784))) = 10368 * (q : ℤ) ^ 2 + 13536 * (q : ℤ) + 4416 := by
    linear_combination (1 + (7776 * (q : ℤ) ^ 4 + 17712 * (q : ℤ) ^ 3 + 15018 * (q : ℤ) ^ 2 + 5621 * (q : ℤ) + 784)) * h1 - hj
  have hW0 : (0 : ℤ) ≤ 0 := by linarith
  have hV0 : (0 : ℤ) < 10368 * (q : ℤ) ^ 2 + 13536 * (q : ℤ) + 4416 := by linarith
  exact ((Int.ediv_emod_unique (r := (B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 17712 * (q : ℤ) ^ 3 + 15018 * (q : ℤ) ^ 2 + 5621 * (q : ℤ) + 784)) (q := 7776 * (q : ℤ) ^ 4 + 17712 * (q : ℤ) ^ 3 + 15018 * (q : ℤ) ^ 2 + 5621 * (q : ℤ) + 784) hpos).2
    ⟨by ring, by linarith, by linarith⟩).1

set_option maxRecDepth 20000 in
lemma val7 (q : ℕ) : (a (12 * q + 7) : ℤ) = 7776 * (q : ℤ) ^ 4 + 20304 * (q : ℤ) ^ 3 + 19770 * (q : ℤ) ^ 2 + 8511 * (q : ℤ) + 1367 := by
  have hS : S (12 * q + 7) = T (12 * q + 7 + 2) := rfl
  obtain ⟨h1, h2, h3⟩ := closed (12 * q + 7 + 2)
  have hj := h3
  clear h2 h3
  unfold a
  rw [hS]
  generalize (T (12 * q + 7 + 2)).esymm 1 = A at h1 ⊢ hj
  generalize (T (12 * q + 7 + 2)).esymm 3 = B at hj ⊢
  push_cast at h1 hj ⊢
  have hA : 48 * (A : ℤ) = 10368 * (q : ℤ) ^ 2 + 15264 * (q : ℤ) + 5616 := by linear_combination h1
  have hq1 : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
  have hq2 : (0 : ℤ) ≤ (q : ℤ) ^ 2 := pow_nonneg hq1 2
  have hq3 : (0 : ℤ) ≤ (q : ℤ) ^ 3 := pow_nonneg hq1 3
  have hq4 : (0 : ℤ) ≤ (q : ℤ) ^ 4 := pow_nonneg hq1 4
  have hP : (0 : ℤ) < 10368 * (q : ℤ) ^ 2 + 15264 * (q : ℤ) + 5616 := by linarith
  have hpos : 0 < (A : ℤ) := by linarith
  have hW : 48 * ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 20304 * (q : ℤ) ^ 3 + 19770 * (q : ℤ) ^ 2 + 8511 * (q : ℤ) + 1367)) = 3456 * (q : ℤ) ^ 2 + 5088 * (q : ℤ) + 1872 := by
    linear_combination hj - (7776 * (q : ℤ) ^ 4 + 20304 * (q : ℤ) ^ 3 + 19770 * (q : ℤ) ^ 2 + 8511 * (q : ℤ) + 1367) * h1
  have hV : 48 * ((A : ℤ) - ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 20304 * (q : ℤ) ^ 3 + 19770 * (q : ℤ) ^ 2 + 8511 * (q : ℤ) + 1367))) = 6912 * (q : ℤ) ^ 2 + 10176 * (q : ℤ) + 3744 := by
    linear_combination (1 + (7776 * (q : ℤ) ^ 4 + 20304 * (q : ℤ) ^ 3 + 19770 * (q : ℤ) ^ 2 + 8511 * (q : ℤ) + 1367)) * h1 - hj
  have hW0 : (0 : ℤ) ≤ 3456 * (q : ℤ) ^ 2 + 5088 * (q : ℤ) + 1872 := by linarith
  have hV0 : (0 : ℤ) < 6912 * (q : ℤ) ^ 2 + 10176 * (q : ℤ) + 3744 := by linarith
  exact ((Int.ediv_emod_unique (r := (B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 20304 * (q : ℤ) ^ 3 + 19770 * (q : ℤ) ^ 2 + 8511 * (q : ℤ) + 1367)) (q := 7776 * (q : ℤ) ^ 4 + 20304 * (q : ℤ) ^ 3 + 19770 * (q : ℤ) ^ 2 + 8511 * (q : ℤ) + 1367) hpos).2
    ⟨by ring, by linarith, by linarith⟩).1

set_option maxRecDepth 20000 in
lemma val8 (q : ℕ) : (a (12 * q + 8) : ℤ) = 7776 * (q : ℤ) ^ 4 + 22896 * (q : ℤ) ^ 3 + 25170 * (q : ℤ) ^ 2 + 12247 * (q : ℤ) + 2226 := by
  have hS : S (12 * q + 8) = T (12 * q + 8 + 2) := rfl
  obtain ⟨h1, h2, h3⟩ := closed (12 * q + 8 + 2)
  have hj := h3
  clear h2 h3
  unfold a
  rw [hS]
  generalize (T (12 * q + 8 + 2)).esymm 1 = A at h1 ⊢ hj
  generalize (T (12 * q + 8 + 2)).esymm 3 = B at hj ⊢
  push_cast at h1 hj ⊢
  have hA : 48 * (A : ℤ) = 10368 * (q : ℤ) ^ 2 + 16992 * (q : ℤ) + 6960 := by linear_combination h1
  have hq1 : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
  have hq2 : (0 : ℤ) ≤ (q : ℤ) ^ 2 := pow_nonneg hq1 2
  have hq3 : (0 : ℤ) ≤ (q : ℤ) ^ 3 := pow_nonneg hq1 3
  have hq4 : (0 : ℤ) ≤ (q : ℤ) ^ 4 := pow_nonneg hq1 4
  have hP : (0 : ℤ) < 10368 * (q : ℤ) ^ 2 + 16992 * (q : ℤ) + 6960 := by linarith
  have hpos : 0 < (A : ℤ) := by linarith
  have hW : 48 * ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 22896 * (q : ℤ) ^ 3 + 25170 * (q : ℤ) ^ 2 + 12247 * (q : ℤ) + 2226)) = 0 := by
    linear_combination hj - (7776 * (q : ℤ) ^ 4 + 22896 * (q : ℤ) ^ 3 + 25170 * (q : ℤ) ^ 2 + 12247 * (q : ℤ) + 2226) * h1
  have hV : 48 * ((A : ℤ) - ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 22896 * (q : ℤ) ^ 3 + 25170 * (q : ℤ) ^ 2 + 12247 * (q : ℤ) + 2226))) = 10368 * (q : ℤ) ^ 2 + 16992 * (q : ℤ) + 6960 := by
    linear_combination (1 + (7776 * (q : ℤ) ^ 4 + 22896 * (q : ℤ) ^ 3 + 25170 * (q : ℤ) ^ 2 + 12247 * (q : ℤ) + 2226)) * h1 - hj
  have hW0 : (0 : ℤ) ≤ 0 := by linarith
  have hV0 : (0 : ℤ) < 10368 * (q : ℤ) ^ 2 + 16992 * (q : ℤ) + 6960 := by linarith
  exact ((Int.ediv_emod_unique (r := (B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 22896 * (q : ℤ) ^ 3 + 25170 * (q : ℤ) ^ 2 + 12247 * (q : ℤ) + 2226)) (q := 7776 * (q : ℤ) ^ 4 + 22896 * (q : ℤ) ^ 3 + 25170 * (q : ℤ) ^ 2 + 12247 * (q : ℤ) + 2226) hpos).2
    ⟨by ring, by linarith, by linarith⟩).1

set_option maxRecDepth 20000 in
lemma val9 (q : ℕ) : (a (12 * q + 9) : ℤ) = 7776 * (q : ℤ) ^ 4 + 25488 * (q : ℤ) ^ 3 + 31218 * (q : ℤ) ^ 2 + 16937 * (q : ℤ) + 3435 := by
  have hS : S (12 * q + 9) = T (12 * q + 9 + 2) := rfl
  obtain ⟨h1, h2, h3⟩ := closed (12 * q + 9 + 2)
  have hj := h3
  clear h2 h3
  unfold a
  rw [hS]
  generalize (T (12 * q + 9 + 2)).esymm 1 = A at h1 ⊢ hj
  generalize (T (12 * q + 9 + 2)).esymm 3 = B at hj ⊢
  push_cast at h1 hj ⊢
  have hA : 48 * (A : ℤ) = 10368 * (q : ℤ) ^ 2 + 18720 * (q : ℤ) + 8448 := by linear_combination h1
  have hq1 : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
  have hq2 : (0 : ℤ) ≤ (q : ℤ) ^ 2 := pow_nonneg hq1 2
  have hq3 : (0 : ℤ) ≤ (q : ℤ) ^ 3 := pow_nonneg hq1 3
  have hq4 : (0 : ℤ) ≤ (q : ℤ) ^ 4 := pow_nonneg hq1 4
  have hP : (0 : ℤ) < 10368 * (q : ℤ) ^ 2 + 18720 * (q : ℤ) + 8448 := by linarith
  have hpos : 0 < (A : ℤ) := by linarith
  have hW : 48 * ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 25488 * (q : ℤ) ^ 3 + 31218 * (q : ℤ) ^ 2 + 16937 * (q : ℤ) + 3435)) = 0 := by
    linear_combination hj - (7776 * (q : ℤ) ^ 4 + 25488 * (q : ℤ) ^ 3 + 31218 * (q : ℤ) ^ 2 + 16937 * (q : ℤ) + 3435) * h1
  have hV : 48 * ((A : ℤ) - ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 25488 * (q : ℤ) ^ 3 + 31218 * (q : ℤ) ^ 2 + 16937 * (q : ℤ) + 3435))) = 10368 * (q : ℤ) ^ 2 + 18720 * (q : ℤ) + 8448 := by
    linear_combination (1 + (7776 * (q : ℤ) ^ 4 + 25488 * (q : ℤ) ^ 3 + 31218 * (q : ℤ) ^ 2 + 16937 * (q : ℤ) + 3435)) * h1 - hj
  have hW0 : (0 : ℤ) ≤ 0 := by linarith
  have hV0 : (0 : ℤ) < 10368 * (q : ℤ) ^ 2 + 18720 * (q : ℤ) + 8448 := by linarith
  exact ((Int.ediv_emod_unique (r := (B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 25488 * (q : ℤ) ^ 3 + 31218 * (q : ℤ) ^ 2 + 16937 * (q : ℤ) + 3435)) (q := 7776 * (q : ℤ) ^ 4 + 25488 * (q : ℤ) ^ 3 + 31218 * (q : ℤ) ^ 2 + 16937 * (q : ℤ) + 3435) hpos).2
    ⟨by ring, by linarith, by linarith⟩).1

set_option maxRecDepth 20000 in
lemma val10 (q : ℕ) : (a (12 * q + 10) : ℤ) = 7776 * (q : ℤ) ^ 4 + 28080 * (q : ℤ) ^ 3 + 37914 * (q : ℤ) ^ 2 + 22689 * (q : ℤ) + 5078 := by
  have hS : S (12 * q + 10) = T (12 * q + 10 + 2) := rfl
  obtain ⟨h1, h2, h3⟩ := closed (12 * q + 10 + 2)
  have hj := h3
  clear h2 h3
  unfold a
  rw [hS]
  generalize (T (12 * q + 10 + 2)).esymm 1 = A at h1 ⊢ hj
  generalize (T (12 * q + 10 + 2)).esymm 3 = B at hj ⊢
  push_cast at h1 hj ⊢
  have hA : 48 * (A : ℤ) = 10368 * (q : ℤ) ^ 2 + 20448 * (q : ℤ) + 10080 := by linear_combination h1
  have hq1 : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
  have hq2 : (0 : ℤ) ≤ (q : ℤ) ^ 2 := pow_nonneg hq1 2
  have hq3 : (0 : ℤ) ≤ (q : ℤ) ^ 3 := pow_nonneg hq1 3
  have hq4 : (0 : ℤ) ≤ (q : ℤ) ^ 4 := pow_nonneg hq1 4
  have hP : (0 : ℤ) < 10368 * (q : ℤ) ^ 2 + 20448 * (q : ℤ) + 10080 := by linarith
  have hpos : 0 < (A : ℤ) := by linarith
  have hW : 48 * ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 28080 * (q : ℤ) ^ 3 + 37914 * (q : ℤ) ^ 2 + 22689 * (q : ℤ) + 5078)) = 3456 * (q : ℤ) ^ 2 + 6816 * (q : ℤ) + 3360 := by
    linear_combination hj - (7776 * (q : ℤ) ^ 4 + 28080 * (q : ℤ) ^ 3 + 37914 * (q : ℤ) ^ 2 + 22689 * (q : ℤ) + 5078) * h1
  have hV : 48 * ((A : ℤ) - ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 28080 * (q : ℤ) ^ 3 + 37914 * (q : ℤ) ^ 2 + 22689 * (q : ℤ) + 5078))) = 6912 * (q : ℤ) ^ 2 + 13632 * (q : ℤ) + 6720 := by
    linear_combination (1 + (7776 * (q : ℤ) ^ 4 + 28080 * (q : ℤ) ^ 3 + 37914 * (q : ℤ) ^ 2 + 22689 * (q : ℤ) + 5078)) * h1 - hj
  have hW0 : (0 : ℤ) ≤ 3456 * (q : ℤ) ^ 2 + 6816 * (q : ℤ) + 3360 := by linarith
  have hV0 : (0 : ℤ) < 6912 * (q : ℤ) ^ 2 + 13632 * (q : ℤ) + 6720 := by linarith
  exact ((Int.ediv_emod_unique (r := (B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 28080 * (q : ℤ) ^ 3 + 37914 * (q : ℤ) ^ 2 + 22689 * (q : ℤ) + 5078)) (q := 7776 * (q : ℤ) ^ 4 + 28080 * (q : ℤ) ^ 3 + 37914 * (q : ℤ) ^ 2 + 22689 * (q : ℤ) + 5078) hpos).2
    ⟨by ring, by linarith, by linarith⟩).1

set_option maxRecDepth 20000 in
lemma val11 (q : ℕ) : (a (12 * q + 11) : ℤ) = 7776 * (q : ℤ) ^ 4 + 30672 * (q : ℤ) ^ 3 + 45258 * (q : ℤ) ^ 2 + 29611 * (q : ℤ) + 7249 := by
  have hS : S (12 * q + 11) = T (12 * q + 11 + 2) := rfl
  obtain ⟨h1, h2, h3⟩ := closed (12 * q + 11 + 2)
  have hj := h3
  clear h2 h3
  unfold a
  rw [hS]
  generalize (T (12 * q + 11 + 2)).esymm 1 = A at h1 ⊢ hj
  generalize (T (12 * q + 11 + 2)).esymm 3 = B at hj ⊢
  push_cast at h1 hj ⊢
  have hA : 48 * (A : ℤ) = 10368 * (q : ℤ) ^ 2 + 22176 * (q : ℤ) + 11856 := by linear_combination h1
  have hq1 : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
  have hq2 : (0 : ℤ) ≤ (q : ℤ) ^ 2 := pow_nonneg hq1 2
  have hq3 : (0 : ℤ) ≤ (q : ℤ) ^ 3 := pow_nonneg hq1 3
  have hq4 : (0 : ℤ) ≤ (q : ℤ) ^ 4 := pow_nonneg hq1 4
  have hP : (0 : ℤ) < 10368 * (q : ℤ) ^ 2 + 22176 * (q : ℤ) + 11856 := by linarith
  have hpos : 0 < (A : ℤ) := by linarith
  have hW : 48 * ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 30672 * (q : ℤ) ^ 3 + 45258 * (q : ℤ) ^ 2 + 29611 * (q : ℤ) + 7249)) = 0 := by
    linear_combination hj - (7776 * (q : ℤ) ^ 4 + 30672 * (q : ℤ) ^ 3 + 45258 * (q : ℤ) ^ 2 + 29611 * (q : ℤ) + 7249) * h1
  have hV : 48 * ((A : ℤ) - ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 30672 * (q : ℤ) ^ 3 + 45258 * (q : ℤ) ^ 2 + 29611 * (q : ℤ) + 7249))) = 10368 * (q : ℤ) ^ 2 + 22176 * (q : ℤ) + 11856 := by
    linear_combination (1 + (7776 * (q : ℤ) ^ 4 + 30672 * (q : ℤ) ^ 3 + 45258 * (q : ℤ) ^ 2 + 29611 * (q : ℤ) + 7249)) * h1 - hj
  have hW0 : (0 : ℤ) ≤ 0 := by linarith
  have hV0 : (0 : ℤ) < 10368 * (q : ℤ) ^ 2 + 22176 * (q : ℤ) + 11856 := by linarith
  exact ((Int.ediv_emod_unique (r := (B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 30672 * (q : ℤ) ^ 3 + 45258 * (q : ℤ) ^ 2 + 29611 * (q : ℤ) + 7249)) (q := 7776 * (q : ℤ) ^ 4 + 30672 * (q : ℤ) ^ 3 + 45258 * (q : ℤ) ^ 2 + 29611 * (q : ℤ) + 7249) hpos).2
    ⟨by ring, by linarith, by linarith⟩).1

set_option maxRecDepth 20000 in
lemma val12 (q : ℕ) : (a (12 * q + 12) : ℤ) = 7776 * (q : ℤ) ^ 4 + 33264 * (q : ℤ) ^ 3 + 53250 * (q : ℤ) ^ 2 + 37811 * (q : ℤ) + 10049 := by
  have hS : S (12 * q + 12) = T (12 * q + 12 + 2) := rfl
  obtain ⟨h1, h2, h3⟩ := closed (12 * q + 12 + 2)
  have hj := h3
  clear h2 h3
  unfold a
  rw [hS]
  generalize (T (12 * q + 12 + 2)).esymm 1 = A at h1 ⊢ hj
  generalize (T (12 * q + 12 + 2)).esymm 3 = B at hj ⊢
  push_cast at h1 hj ⊢
  have hA : 48 * (A : ℤ) = 10368 * (q : ℤ) ^ 2 + 23904 * (q : ℤ) + 13776 := by linear_combination h1
  have hq1 : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
  have hq2 : (0 : ℤ) ≤ (q : ℤ) ^ 2 := pow_nonneg hq1 2
  have hq3 : (0 : ℤ) ≤ (q : ℤ) ^ 3 := pow_nonneg hq1 3
  have hq4 : (0 : ℤ) ≤ (q : ℤ) ^ 4 := pow_nonneg hq1 4
  have hP : (0 : ℤ) < 10368 * (q : ℤ) ^ 2 + 23904 * (q : ℤ) + 13776 := by linarith
  have hpos : 0 < (A : ℤ) := by linarith
  have hW : 48 * ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 33264 * (q : ℤ) ^ 3 + 53250 * (q : ℤ) ^ 2 + 37811 * (q : ℤ) + 10049)) = 0 := by
    linear_combination hj - (7776 * (q : ℤ) ^ 4 + 33264 * (q : ℤ) ^ 3 + 53250 * (q : ℤ) ^ 2 + 37811 * (q : ℤ) + 10049) * h1
  have hV : 48 * ((A : ℤ) - ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 33264 * (q : ℤ) ^ 3 + 53250 * (q : ℤ) ^ 2 + 37811 * (q : ℤ) + 10049))) = 10368 * (q : ℤ) ^ 2 + 23904 * (q : ℤ) + 13776 := by
    linear_combination (1 + (7776 * (q : ℤ) ^ 4 + 33264 * (q : ℤ) ^ 3 + 53250 * (q : ℤ) ^ 2 + 37811 * (q : ℤ) + 10049)) * h1 - hj
  have hW0 : (0 : ℤ) ≤ 0 := by linarith
  have hV0 : (0 : ℤ) < 10368 * (q : ℤ) ^ 2 + 23904 * (q : ℤ) + 13776 := by linarith
  exact ((Int.ediv_emod_unique (r := (B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 33264 * (q : ℤ) ^ 3 + 53250 * (q : ℤ) ^ 2 + 37811 * (q : ℤ) + 10049)) (q := 7776 * (q : ℤ) ^ 4 + 33264 * (q : ℤ) ^ 3 + 53250 * (q : ℤ) ^ 2 + 37811 * (q : ℤ) + 10049) hpos).2
    ⟨by ring, by linarith, by linarith⟩).1

lemma va1 : a 1 = 2 := by
  have h := val1 0
  norm_num at h
  exact_mod_cast h

lemma va2 : a 2 = 19 := by
  have h := val2 0
  norm_num at h
  exact_mod_cast h

lemma va3 : a 3 = 71 := by
  have h := val3 0
  norm_num at h
  exact_mod_cast h

lemma va4 : a 4 = 188 := by
  have h := val4 0
  norm_num at h
  exact_mod_cast h

lemma va5 : a 5 = 410 := by
  have h := val5 0
  norm_num at h
  exact_mod_cast h

lemma va6 : a 6 = 784 := by
  have h := val6 0
  norm_num at h
  exact_mod_cast h

lemma va7 : a 7 = 1367 := by
  have h := val7 0
  norm_num at h
  exact_mod_cast h

lemma rec (n : ℕ) (hn : 8 ≤ n) : (a n : ℤ) = 4 * (a (n - 1) : ℤ) - 6 * (a (n - 2) : ℤ) + 5 * (a (n - 3) : ℤ) - 5 * (a (n - 4) : ℤ) + 6 * (a (n - 5) : ℤ) - 4 * (a (n - 6) : ℤ) + (a (n - 7) : ℤ) := by
  obtain ⟨q, s, hs, hq⟩ : ∃ q s, s < 12 ∧ n = 12 * q + s + 8 :=
    ⟨(n - 8) / 12, (n - 8) % 12, Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases s
  · have e0 : n = 12 * q + 8 := by omega
    have e1 : n - 1 = 12 * q + 7 := by omega
    have e2 : n - 2 = 12 * q + 6 := by omega
    have e3 : n - 3 = 12 * q + 5 := by omega
    have e4 : n - 4 = 12 * q + 4 := by omega
    have e5 : n - 5 = 12 * q + 3 := by omega
    have e6 : n - 6 = 12 * q + 2 := by omega
    have e7 : n - 7 = 12 * q + 1 := by omega
    rw [e1, e2, e3, e4, e5, e6, e7, e0]
    rw [val8 q, val7 q, val6 q, val5 q, val4 q, val3 q, val2 q, val1 q]
    push_cast
    ring
  · have e0 : n = 12 * q + 9 := by omega
    have e1 : n - 1 = 12 * q + 8 := by omega
    have e2 : n - 2 = 12 * q + 7 := by omega
    have e3 : n - 3 = 12 * q + 6 := by omega
    have e4 : n - 4 = 12 * q + 5 := by omega
    have e5 : n - 5 = 12 * q + 4 := by omega
    have e6 : n - 6 = 12 * q + 3 := by omega
    have e7 : n - 7 = 12 * q + 2 := by omega
    rw [e1, e2, e3, e4, e5, e6, e7, e0]
    rw [val9 q, val8 q, val7 q, val6 q, val5 q, val4 q, val3 q, val2 q]
    push_cast
    ring
  · have e0 : n = 12 * q + 10 := by omega
    have e1 : n - 1 = 12 * q + 9 := by omega
    have e2 : n - 2 = 12 * q + 8 := by omega
    have e3 : n - 3 = 12 * q + 7 := by omega
    have e4 : n - 4 = 12 * q + 6 := by omega
    have e5 : n - 5 = 12 * q + 5 := by omega
    have e6 : n - 6 = 12 * q + 4 := by omega
    have e7 : n - 7 = 12 * q + 3 := by omega
    rw [e1, e2, e3, e4, e5, e6, e7, e0]
    rw [val10 q, val9 q, val8 q, val7 q, val6 q, val5 q, val4 q, val3 q]
    push_cast
    ring
  · have e0 : n = 12 * q + 11 := by omega
    have e1 : n - 1 = 12 * q + 10 := by omega
    have e2 : n - 2 = 12 * q + 9 := by omega
    have e3 : n - 3 = 12 * q + 8 := by omega
    have e4 : n - 4 = 12 * q + 7 := by omega
    have e5 : n - 5 = 12 * q + 6 := by omega
    have e6 : n - 6 = 12 * q + 5 := by omega
    have e7 : n - 7 = 12 * q + 4 := by omega
    rw [e1, e2, e3, e4, e5, e6, e7, e0]
    rw [val11 q, val10 q, val9 q, val8 q, val7 q, val6 q, val5 q, val4 q]
    push_cast
    ring
  · have e0 : n = 12 * q + 12 := by omega
    have e1 : n - 1 = 12 * q + 11 := by omega
    have e2 : n - 2 = 12 * q + 10 := by omega
    have e3 : n - 3 = 12 * q + 9 := by omega
    have e4 : n - 4 = 12 * q + 8 := by omega
    have e5 : n - 5 = 12 * q + 7 := by omega
    have e6 : n - 6 = 12 * q + 6 := by omega
    have e7 : n - 7 = 12 * q + 5 := by omega
    rw [e1, e2, e3, e4, e5, e6, e7, e0]
    rw [val12 q, val11 q, val10 q, val9 q, val8 q, val7 q, val6 q, val5 q]
    push_cast
    ring
  · have e0 : n = 12 * (q + 1) + 1 := by omega
    have e1 : n - 1 = 12 * q + 12 := by omega
    have e2 : n - 2 = 12 * q + 11 := by omega
    have e3 : n - 3 = 12 * q + 10 := by omega
    have e4 : n - 4 = 12 * q + 9 := by omega
    have e5 : n - 5 = 12 * q + 8 := by omega
    have e6 : n - 6 = 12 * q + 7 := by omega
    have e7 : n - 7 = 12 * q + 6 := by omega
    rw [e1, e2, e3, e4, e5, e6, e7, e0]
    rw [val1 (q + 1), val12 q, val11 q, val10 q, val9 q, val8 q, val7 q, val6 q]
    push_cast
    ring
  · have e0 : n = 12 * (q + 1) + 2 := by omega
    have e1 : n - 1 = 12 * (q + 1) + 1 := by omega
    have e2 : n - 2 = 12 * q + 12 := by omega
    have e3 : n - 3 = 12 * q + 11 := by omega
    have e4 : n - 4 = 12 * q + 10 := by omega
    have e5 : n - 5 = 12 * q + 9 := by omega
    have e6 : n - 6 = 12 * q + 8 := by omega
    have e7 : n - 7 = 12 * q + 7 := by omega
    rw [e1, e2, e3, e4, e5, e6, e7, e0]
    rw [val2 (q + 1), val1 (q + 1), val12 q, val11 q, val10 q, val9 q, val8 q, val7 q]
    push_cast
    ring
  · have e0 : n = 12 * (q + 1) + 3 := by omega
    have e1 : n - 1 = 12 * (q + 1) + 2 := by omega
    have e2 : n - 2 = 12 * (q + 1) + 1 := by omega
    have e3 : n - 3 = 12 * q + 12 := by omega
    have e4 : n - 4 = 12 * q + 11 := by omega
    have e5 : n - 5 = 12 * q + 10 := by omega
    have e6 : n - 6 = 12 * q + 9 := by omega
    have e7 : n - 7 = 12 * q + 8 := by omega
    rw [e1, e2, e3, e4, e5, e6, e7, e0]
    rw [val3 (q + 1), val2 (q + 1), val1 (q + 1), val12 q, val11 q, val10 q, val9 q, val8 q]
    push_cast
    ring
  · have e0 : n = 12 * (q + 1) + 4 := by omega
    have e1 : n - 1 = 12 * (q + 1) + 3 := by omega
    have e2 : n - 2 = 12 * (q + 1) + 2 := by omega
    have e3 : n - 3 = 12 * (q + 1) + 1 := by omega
    have e4 : n - 4 = 12 * q + 12 := by omega
    have e5 : n - 5 = 12 * q + 11 := by omega
    have e6 : n - 6 = 12 * q + 10 := by omega
    have e7 : n - 7 = 12 * q + 9 := by omega
    rw [e1, e2, e3, e4, e5, e6, e7, e0]
    rw [val4 (q + 1), val3 (q + 1), val2 (q + 1), val1 (q + 1), val12 q, val11 q, val10 q, val9 q]
    push_cast
    ring
  · have e0 : n = 12 * (q + 1) + 5 := by omega
    have e1 : n - 1 = 12 * (q + 1) + 4 := by omega
    have e2 : n - 2 = 12 * (q + 1) + 3 := by omega
    have e3 : n - 3 = 12 * (q + 1) + 2 := by omega
    have e4 : n - 4 = 12 * (q + 1) + 1 := by omega
    have e5 : n - 5 = 12 * q + 12 := by omega
    have e6 : n - 6 = 12 * q + 11 := by omega
    have e7 : n - 7 = 12 * q + 10 := by omega
    rw [e1, e2, e3, e4, e5, e6, e7, e0]
    rw [val5 (q + 1), val4 (q + 1), val3 (q + 1), val2 (q + 1), val1 (q + 1), val12 q, val11 q, val10 q]
    push_cast
    ring
  · have e0 : n = 12 * (q + 1) + 6 := by omega
    have e1 : n - 1 = 12 * (q + 1) + 5 := by omega
    have e2 : n - 2 = 12 * (q + 1) + 4 := by omega
    have e3 : n - 3 = 12 * (q + 1) + 3 := by omega
    have e4 : n - 4 = 12 * (q + 1) + 2 := by omega
    have e5 : n - 5 = 12 * (q + 1) + 1 := by omega
    have e6 : n - 6 = 12 * q + 12 := by omega
    have e7 : n - 7 = 12 * q + 11 := by omega
    rw [e1, e2, e3, e4, e5, e6, e7, e0]
    rw [val6 (q + 1), val5 (q + 1), val4 (q + 1), val3 (q + 1), val2 (q + 1), val1 (q + 1), val12 q, val11 q]
    push_cast
    ring
  · have e0 : n = 12 * (q + 1) + 7 := by omega
    have e1 : n - 1 = 12 * (q + 1) + 6 := by omega
    have e2 : n - 2 = 12 * (q + 1) + 5 := by omega
    have e3 : n - 3 = 12 * (q + 1) + 4 := by omega
    have e4 : n - 4 = 12 * (q + 1) + 3 := by omega
    have e5 : n - 5 = 12 * (q + 1) + 2 := by omega
    have e6 : n - 6 = 12 * (q + 1) + 1 := by omega
    have e7 : n - 7 = 12 * q + 12 := by omega
    rw [e1, e2, e3, e4, e5, e6, e7, e0]
    rw [val7 (q + 1), val6 (q + 1), val5 (q + 1), val4 (q + 1), val3 (q + 1), val2 (q + 1), val1 (q + 1), val12 q]
    push_cast
    ring

end OMA.P024220

theorem OMA.solution : type_of% @OMA.S_oeis_a024220.main := by
  have part1 := OMA.P024220.rec
  refine ⟨part1, ?_⟩
  have key : -(PowerSeries.C (1 : ℤ) * PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (OMA.S_oeis_a024220.a n : ℤ)))
      + (PowerSeries.C (4 : ℤ) * (PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (OMA.S_oeis_a024220.a n : ℤ)) * PowerSeries.X ^ 1))
      - (PowerSeries.C (6 : ℤ) * (PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (OMA.S_oeis_a024220.a n : ℤ)) * PowerSeries.X ^ 2))
      + (PowerSeries.C (5 : ℤ) * (PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (OMA.S_oeis_a024220.a n : ℤ)) * PowerSeries.X ^ 3))
      - (PowerSeries.C (5 : ℤ) * (PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (OMA.S_oeis_a024220.a n : ℤ)) * PowerSeries.X ^ 4))
      + (PowerSeries.C (6 : ℤ) * (PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (OMA.S_oeis_a024220.a n : ℤ)) * PowerSeries.X ^ 5))
      - (PowerSeries.C (4 : ℤ) * (PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (OMA.S_oeis_a024220.a n : ℤ)) * PowerSeries.X ^ 6))
      + (PowerSeries.C (1 : ℤ) * (PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (OMA.S_oeis_a024220.a n : ℤ)) * PowerSeries.X ^ 7))
      - (-(PowerSeries.X ^ 1 * PowerSeries.C (2 : ℤ))
      - (PowerSeries.X ^ 2 * PowerSeries.C (11 : ℤ))
      - (PowerSeries.X ^ 3 * PowerSeries.C (7 : ℤ))
      - (PowerSeries.X ^ 4 * PowerSeries.C (8 : ℤ))
      + (PowerSeries.X ^ 5 * PowerSeries.C (1 : ℤ))) = 0 := by
    ext n
    simp only [map_add, map_sub, map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
      PowerSeries.coeff_mk, PowerSeries.coeff_mul_C, PowerSeries.coeff_X_pow, PowerSeries.coeff_X,
      PowerSeries.coeff_C, map_zero]
    rcases Nat.lt_or_ge n 8 with hlt | hge
    · interval_cases n <;> norm_num [OMA.P024220.va1, OMA.P024220.va2, OMA.P024220.va3, OMA.P024220.va4, OMA.P024220.va5, OMA.P024220.va6, OMA.P024220.va7]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
      have h := part1 (m + 8) (by omega)
      have z1 : ¬ (m + 8 = 1) := by omega
      have z2 : ¬ (m + 8 = 2) := by omega
      have z3 : ¬ (m + 8 = 3) := by omega
      have z4 : ¬ (m + 8 = 4) := by omega
      have z5 : ¬ (m + 8 = 5) := by omega
      have y0 : ¬ (m + 8 = 0) := by omega
      have y1 : ¬ (m + 8 - 1 = 0) := by omega
      have y2 : ¬ (m + 8 - 2 = 0) := by omega
      have y3 : ¬ (m + 8 - 3 = 0) := by omega
      have y4 : ¬ (m + 8 - 4 = 0) := by omega
      have y5 : ¬ (m + 8 - 5 = 0) := by omega
      have y6 : ¬ (m + 8 - 6 = 0) := by omega
      have y7 : ¬ (m + 8 - 7 = 0) := by omega
      have w1 : 1 ≤ m + 8 := by omega
      have w2 : 2 ≤ m + 8 := by omega
      have w3 : 3 ≤ m + 8 := by omega
      have w4 : 4 ≤ m + 8 := by omega
      have w5 : 5 ≤ m + 8 := by omega
      have w6 : 6 ≤ m + 8 := by omega
      have w7 : 7 ≤ m + 8 := by omega
      simp only [z1, z2, z3, z4, z5, y0, y1, y2, y3, y4, y5, y6, y7, w1, w2, w3, w4, w5, w6, w7, if_true, if_false, zero_mul, mul_zero, add_zero, sub_zero]
      linear_combination (-1) * h
  simp only [map_ofNat, map_one] at key
  linear_combination key
