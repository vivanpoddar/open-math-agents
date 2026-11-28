import OMAStatements.S_oeis_a024399
import Mathlib

namespace OMA.P024399

/-- S(n) over the natural numbers. -/
def S (n : ℕ) : Multiset ℕ := (Multiset.range (n + 2)).map (fun i => 3 * i + 2)

/-- The floor of e_3(S(n)) / e_1(S(n)), computed in the natural numbers. -/
def a (n : ℕ) : ℕ := (S n).esymm 3 / (S n).esymm 1

/-- The first N terms of the arithmetic progression. -/
def T (N : ℕ) : Multiset ℕ := (Multiset.range N).map (fun i => 3 * i + 2)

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

lemma T_succ (N : ℕ) : T (N + 1) = (3 * N + 2) ::ₘ T N := by
  unfold T
  rw [Multiset.range_succ, Multiset.map_cons]

lemma e1_succ (N : ℕ) : (T (N + 1)).esymm 1 = (T N).esymm 1 + (3 * N + 2) := by
  rw [T_succ, esymm_cons, e_zero, mul_one]

lemma e2_succ (N : ℕ) : (T (N + 1)).esymm 2 = (T N).esymm 2 + (3 * N + 2) * (T N).esymm 1 := by
  rw [T_succ, esymm_cons]

lemma e3_succ (N : ℕ) : (T (N + 1)).esymm 3 = (T N).esymm 3 + (3 * N + 2) * (T N).esymm 2 := by
  rw [T_succ, esymm_cons]

lemma closed (N : ℕ) :
    48 * (((T N).esymm 1 : ℕ) : ℤ) = 72 * (N : ℤ) ^ 2 + 24 * (N : ℤ) ∧
    48 * (((T N).esymm 2 : ℕ) : ℤ) = 54 * (N : ℤ) ^ 4 - 36 * (N : ℤ) ^ 3 - 30 * (N : ℤ) ^ 2 + 12 * (N : ℤ) ∧
    48 * (((T N).esymm 3 : ℕ) : ℤ) = 27 * (N : ℤ) ^ 6 - 81 * (N : ℤ) ^ 5 + 27 * (N : ℤ) ^ 4 + 73 * (N : ℤ) ^ 3 - 30 * (N : ℤ) ^ 2 - 16 * (N : ℤ) := by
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
      linear_combination h1 + 48 * (3 * (N : ℤ) + 2)
    · rw [e2_succ]
      push_cast
      linear_combination h2 + (3 * (N : ℤ) + 2) * h1
    · rw [e3_succ]
      push_cast
      linear_combination h3 + (3 * (N : ℤ) + 2) * h2

set_option maxRecDepth 20000 in
lemma val1 (q : ℕ) : (a (12 * q + 1) : ℤ) = 7776 * (q : ℤ) ^ 4 + 5616 * (q : ℤ) ^ 3 + 1410 * (q : ℤ) ^ 2 + 147 * (q : ℤ) + 5 := by
  have hS : S (12 * q + 1) = T (12 * q + 1 + 2) := rfl
  obtain ⟨h1, h2, h3⟩ := closed (12 * q + 1 + 2)
  have hj := h3
  clear h2 h3
  unfold a
  rw [hS]
  generalize (T (12 * q + 1 + 2)).esymm 1 = A at h1 ⊢ hj
  generalize (T (12 * q + 1 + 2)).esymm 3 = B at hj ⊢
  push_cast at h1 hj ⊢
  have hA : 48 * (A : ℤ) = 10368 * (q : ℤ) ^ 2 + 5472 * (q : ℤ) + 720 := by linear_combination h1
  have hq1 : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
  have hq2 : (0 : ℤ) ≤ (q : ℤ) ^ 2 := pow_nonneg hq1 2
  have hq3 : (0 : ℤ) ≤ (q : ℤ) ^ 3 := pow_nonneg hq1 3
  have hq4 : (0 : ℤ) ≤ (q : ℤ) ^ 4 := pow_nonneg hq1 4
  have hP : (0 : ℤ) < 10368 * (q : ℤ) ^ 2 + 5472 * (q : ℤ) + 720 := by linarith
  have hpos : 0 < (A : ℤ) := by linarith
  have hW : 48 * ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 5616 * (q : ℤ) ^ 3 + 1410 * (q : ℤ) ^ 2 + 147 * (q : ℤ) + 5)) = 3456 * (q : ℤ) ^ 2 + 1824 * (q : ℤ) + 240 := by
    linear_combination hj - (7776 * (q : ℤ) ^ 4 + 5616 * (q : ℤ) ^ 3 + 1410 * (q : ℤ) ^ 2 + 147 * (q : ℤ) + 5) * h1
  have hV : 48 * ((A : ℤ) - ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 5616 * (q : ℤ) ^ 3 + 1410 * (q : ℤ) ^ 2 + 147 * (q : ℤ) + 5))) = 6912 * (q : ℤ) ^ 2 + 3648 * (q : ℤ) + 480 := by
    linear_combination (1 + (7776 * (q : ℤ) ^ 4 + 5616 * (q : ℤ) ^ 3 + 1410 * (q : ℤ) ^ 2 + 147 * (q : ℤ) + 5)) * h1 - hj
  have hW0 : (0 : ℤ) ≤ 3456 * (q : ℤ) ^ 2 + 1824 * (q : ℤ) + 240 := by linarith
  have hV0 : (0 : ℤ) < 6912 * (q : ℤ) ^ 2 + 3648 * (q : ℤ) + 480 := by linarith
  exact ((Int.ediv_emod_unique (r := (B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 5616 * (q : ℤ) ^ 3 + 1410 * (q : ℤ) ^ 2 + 147 * (q : ℤ) + 5)) (q := 7776 * (q : ℤ) ^ 4 + 5616 * (q : ℤ) ^ 3 + 1410 * (q : ℤ) ^ 2 + 147 * (q : ℤ) + 5) hpos).2
    ⟨by ring, by linarith, by linarith⟩).1

set_option maxRecDepth 20000 in
lemma val2 (q : ℕ) : (a (12 * q + 2) : ℤ) = 7776 * (q : ℤ) ^ 4 + 8208 * (q : ℤ) ^ 3 + 3138 * (q : ℤ) ^ 2 + 517 * (q : ℤ) + 31 := by
  have hS : S (12 * q + 2) = T (12 * q + 2 + 2) := rfl
  obtain ⟨h1, h2, h3⟩ := closed (12 * q + 2 + 2)
  have hj := h3
  clear h2 h3
  unfold a
  rw [hS]
  generalize (T (12 * q + 2 + 2)).esymm 1 = A at h1 ⊢ hj
  generalize (T (12 * q + 2 + 2)).esymm 3 = B at hj ⊢
  push_cast at h1 hj ⊢
  have hA : 48 * (A : ℤ) = 10368 * (q : ℤ) ^ 2 + 7200 * (q : ℤ) + 1248 := by linear_combination h1
  have hq1 : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
  have hq2 : (0 : ℤ) ≤ (q : ℤ) ^ 2 := pow_nonneg hq1 2
  have hq3 : (0 : ℤ) ≤ (q : ℤ) ^ 3 := pow_nonneg hq1 3
  have hq4 : (0 : ℤ) ≤ (q : ℤ) ^ 4 := pow_nonneg hq1 4
  have hP : (0 : ℤ) < 10368 * (q : ℤ) ^ 2 + 7200 * (q : ℤ) + 1248 := by linarith
  have hpos : 0 < (A : ℤ) := by linarith
  have hW : 48 * ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 8208 * (q : ℤ) ^ 3 + 3138 * (q : ℤ) ^ 2 + 517 * (q : ℤ) + 31)) = 0 := by
    linear_combination hj - (7776 * (q : ℤ) ^ 4 + 8208 * (q : ℤ) ^ 3 + 3138 * (q : ℤ) ^ 2 + 517 * (q : ℤ) + 31) * h1
  have hV : 48 * ((A : ℤ) - ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 8208 * (q : ℤ) ^ 3 + 3138 * (q : ℤ) ^ 2 + 517 * (q : ℤ) + 31))) = 10368 * (q : ℤ) ^ 2 + 7200 * (q : ℤ) + 1248 := by
    linear_combination (1 + (7776 * (q : ℤ) ^ 4 + 8208 * (q : ℤ) ^ 3 + 3138 * (q : ℤ) ^ 2 + 517 * (q : ℤ) + 31)) * h1 - hj
  have hW0 : (0 : ℤ) ≤ 0 := by linarith
  have hV0 : (0 : ℤ) < 10368 * (q : ℤ) ^ 2 + 7200 * (q : ℤ) + 1248 := by linarith
  exact ((Int.ediv_emod_unique (r := (B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 8208 * (q : ℤ) ^ 3 + 3138 * (q : ℤ) ^ 2 + 517 * (q : ℤ) + 31)) (q := 7776 * (q : ℤ) ^ 4 + 8208 * (q : ℤ) ^ 3 + 3138 * (q : ℤ) ^ 2 + 517 * (q : ℤ) + 31) hpos).2
    ⟨by ring, by linarith, by linarith⟩).1

set_option maxRecDepth 20000 in
lemma val3 (q : ℕ) : (a (12 * q + 3) : ℤ) = 7776 * (q : ℤ) ^ 4 + 10800 * (q : ℤ) ^ 3 + 5514 * (q : ℤ) ^ 2 + 1229 * (q : ℤ) + 101 := by
  have hS : S (12 * q + 3) = T (12 * q + 3 + 2) := rfl
  obtain ⟨h1, h2, h3⟩ := closed (12 * q + 3 + 2)
  have hj := h3
  clear h2 h3
  unfold a
  rw [hS]
  generalize (T (12 * q + 3 + 2)).esymm 1 = A at h1 ⊢ hj
  generalize (T (12 * q + 3 + 2)).esymm 3 = B at hj ⊢
  push_cast at h1 hj ⊢
  have hA : 48 * (A : ℤ) = 10368 * (q : ℤ) ^ 2 + 8928 * (q : ℤ) + 1920 := by linear_combination h1
  have hq1 : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
  have hq2 : (0 : ℤ) ≤ (q : ℤ) ^ 2 := pow_nonneg hq1 2
  have hq3 : (0 : ℤ) ≤ (q : ℤ) ^ 3 := pow_nonneg hq1 3
  have hq4 : (0 : ℤ) ≤ (q : ℤ) ^ 4 := pow_nonneg hq1 4
  have hP : (0 : ℤ) < 10368 * (q : ℤ) ^ 2 + 8928 * (q : ℤ) + 1920 := by linarith
  have hpos : 0 < (A : ℤ) := by linarith
  have hW : 48 * ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 10800 * (q : ℤ) ^ 3 + 5514 * (q : ℤ) ^ 2 + 1229 * (q : ℤ) + 101)) = 0 := by
    linear_combination hj - (7776 * (q : ℤ) ^ 4 + 10800 * (q : ℤ) ^ 3 + 5514 * (q : ℤ) ^ 2 + 1229 * (q : ℤ) + 101) * h1
  have hV : 48 * ((A : ℤ) - ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 10800 * (q : ℤ) ^ 3 + 5514 * (q : ℤ) ^ 2 + 1229 * (q : ℤ) + 101))) = 10368 * (q : ℤ) ^ 2 + 8928 * (q : ℤ) + 1920 := by
    linear_combination (1 + (7776 * (q : ℤ) ^ 4 + 10800 * (q : ℤ) ^ 3 + 5514 * (q : ℤ) ^ 2 + 1229 * (q : ℤ) + 101)) * h1 - hj
  have hW0 : (0 : ℤ) ≤ 0 := by linarith
  have hV0 : (0 : ℤ) < 10368 * (q : ℤ) ^ 2 + 8928 * (q : ℤ) + 1920 := by linarith
  exact ((Int.ediv_emod_unique (r := (B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 10800 * (q : ℤ) ^ 3 + 5514 * (q : ℤ) ^ 2 + 1229 * (q : ℤ) + 101)) (q := 7776 * (q : ℤ) ^ 4 + 10800 * (q : ℤ) ^ 3 + 5514 * (q : ℤ) ^ 2 + 1229 * (q : ℤ) + 101) hpos).2
    ⟨by ring, by linarith, by linarith⟩).1

set_option maxRecDepth 20000 in
lemma val4 (q : ℕ) : (a (12 * q + 4) : ℤ) = 7776 * (q : ℤ) ^ 4 + 13392 * (q : ℤ) ^ 3 + 8538 * (q : ℤ) ^ 2 + 2391 * (q : ℤ) + 248 := by
  have hS : S (12 * q + 4) = T (12 * q + 4 + 2) := rfl
  obtain ⟨h1, h2, h3⟩ := closed (12 * q + 4 + 2)
  have hj := h3
  clear h2 h3
  unfold a
  rw [hS]
  generalize (T (12 * q + 4 + 2)).esymm 1 = A at h1 ⊢ hj
  generalize (T (12 * q + 4 + 2)).esymm 3 = B at hj ⊢
  push_cast at h1 hj ⊢
  have hA : 48 * (A : ℤ) = 10368 * (q : ℤ) ^ 2 + 10656 * (q : ℤ) + 2736 := by linear_combination h1
  have hq1 : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
  have hq2 : (0 : ℤ) ≤ (q : ℤ) ^ 2 := pow_nonneg hq1 2
  have hq3 : (0 : ℤ) ≤ (q : ℤ) ^ 3 := pow_nonneg hq1 3
  have hq4 : (0 : ℤ) ≤ (q : ℤ) ^ 4 := pow_nonneg hq1 4
  have hP : (0 : ℤ) < 10368 * (q : ℤ) ^ 2 + 10656 * (q : ℤ) + 2736 := by linarith
  have hpos : 0 < (A : ℤ) := by linarith
  have hW : 48 * ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 13392 * (q : ℤ) ^ 3 + 8538 * (q : ℤ) ^ 2 + 2391 * (q : ℤ) + 248)) = 3456 * (q : ℤ) ^ 2 + 3552 * (q : ℤ) + 912 := by
    linear_combination hj - (7776 * (q : ℤ) ^ 4 + 13392 * (q : ℤ) ^ 3 + 8538 * (q : ℤ) ^ 2 + 2391 * (q : ℤ) + 248) * h1
  have hV : 48 * ((A : ℤ) - ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 13392 * (q : ℤ) ^ 3 + 8538 * (q : ℤ) ^ 2 + 2391 * (q : ℤ) + 248))) = 6912 * (q : ℤ) ^ 2 + 7104 * (q : ℤ) + 1824 := by
    linear_combination (1 + (7776 * (q : ℤ) ^ 4 + 13392 * (q : ℤ) ^ 3 + 8538 * (q : ℤ) ^ 2 + 2391 * (q : ℤ) + 248)) * h1 - hj
  have hW0 : (0 : ℤ) ≤ 3456 * (q : ℤ) ^ 2 + 3552 * (q : ℤ) + 912 := by linarith
  have hV0 : (0 : ℤ) < 6912 * (q : ℤ) ^ 2 + 7104 * (q : ℤ) + 1824 := by linarith
  exact ((Int.ediv_emod_unique (r := (B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 13392 * (q : ℤ) ^ 3 + 8538 * (q : ℤ) ^ 2 + 2391 * (q : ℤ) + 248)) (q := 7776 * (q : ℤ) ^ 4 + 13392 * (q : ℤ) ^ 3 + 8538 * (q : ℤ) ^ 2 + 2391 * (q : ℤ) + 248) hpos).2
    ⟨by ring, by linarith, by linarith⟩).1

set_option maxRecDepth 20000 in
lemma val5 (q : ℕ) : (a (12 * q + 5) : ℤ) = 7776 * (q : ℤ) ^ 4 + 15984 * (q : ℤ) ^ 3 + 12210 * (q : ℤ) ^ 2 + 4111 * (q : ℤ) + 515 := by
  have hS : S (12 * q + 5) = T (12 * q + 5 + 2) := rfl
  obtain ⟨h1, h2, h3⟩ := closed (12 * q + 5 + 2)
  have hj := h3
  clear h2 h3
  unfold a
  rw [hS]
  generalize (T (12 * q + 5 + 2)).esymm 1 = A at h1 ⊢ hj
  generalize (T (12 * q + 5 + 2)).esymm 3 = B at hj ⊢
  push_cast at h1 hj ⊢
  have hA : 48 * (A : ℤ) = 10368 * (q : ℤ) ^ 2 + 12384 * (q : ℤ) + 3696 := by linear_combination h1
  have hq1 : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
  have hq2 : (0 : ℤ) ≤ (q : ℤ) ^ 2 := pow_nonneg hq1 2
  have hq3 : (0 : ℤ) ≤ (q : ℤ) ^ 3 := pow_nonneg hq1 3
  have hq4 : (0 : ℤ) ≤ (q : ℤ) ^ 4 := pow_nonneg hq1 4
  have hP : (0 : ℤ) < 10368 * (q : ℤ) ^ 2 + 12384 * (q : ℤ) + 3696 := by linarith
  have hpos : 0 < (A : ℤ) := by linarith
  have hW : 48 * ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 15984 * (q : ℤ) ^ 3 + 12210 * (q : ℤ) ^ 2 + 4111 * (q : ℤ) + 515)) = 0 := by
    linear_combination hj - (7776 * (q : ℤ) ^ 4 + 15984 * (q : ℤ) ^ 3 + 12210 * (q : ℤ) ^ 2 + 4111 * (q : ℤ) + 515) * h1
  have hV : 48 * ((A : ℤ) - ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 15984 * (q : ℤ) ^ 3 + 12210 * (q : ℤ) ^ 2 + 4111 * (q : ℤ) + 515))) = 10368 * (q : ℤ) ^ 2 + 12384 * (q : ℤ) + 3696 := by
    linear_combination (1 + (7776 * (q : ℤ) ^ 4 + 15984 * (q : ℤ) ^ 3 + 12210 * (q : ℤ) ^ 2 + 4111 * (q : ℤ) + 515)) * h1 - hj
  have hW0 : (0 : ℤ) ≤ 0 := by linarith
  have hV0 : (0 : ℤ) < 10368 * (q : ℤ) ^ 2 + 12384 * (q : ℤ) + 3696 := by linarith
  exact ((Int.ediv_emod_unique (r := (B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 15984 * (q : ℤ) ^ 3 + 12210 * (q : ℤ) ^ 2 + 4111 * (q : ℤ) + 515)) (q := 7776 * (q : ℤ) ^ 4 + 15984 * (q : ℤ) ^ 3 + 12210 * (q : ℤ) ^ 2 + 4111 * (q : ℤ) + 515) hpos).2
    ⟨by ring, by linarith, by linarith⟩).1

set_option maxRecDepth 20000 in
lemma val6 (q : ℕ) : (a (12 * q + 6) : ℤ) = 7776 * (q : ℤ) ^ 4 + 18576 * (q : ℤ) ^ 3 + 16530 * (q : ℤ) ^ 2 + 6497 * (q : ℤ) + 952 := by
  have hS : S (12 * q + 6) = T (12 * q + 6 + 2) := rfl
  obtain ⟨h1, h2, h3⟩ := closed (12 * q + 6 + 2)
  have hj := h3
  clear h2 h3
  unfold a
  rw [hS]
  generalize (T (12 * q + 6 + 2)).esymm 1 = A at h1 ⊢ hj
  generalize (T (12 * q + 6 + 2)).esymm 3 = B at hj ⊢
  push_cast at h1 hj ⊢
  have hA : 48 * (A : ℤ) = 10368 * (q : ℤ) ^ 2 + 14112 * (q : ℤ) + 4800 := by linear_combination h1
  have hq1 : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
  have hq2 : (0 : ℤ) ≤ (q : ℤ) ^ 2 := pow_nonneg hq1 2
  have hq3 : (0 : ℤ) ≤ (q : ℤ) ^ 3 := pow_nonneg hq1 3
  have hq4 : (0 : ℤ) ≤ (q : ℤ) ^ 4 := pow_nonneg hq1 4
  have hP : (0 : ℤ) < 10368 * (q : ℤ) ^ 2 + 14112 * (q : ℤ) + 4800 := by linarith
  have hpos : 0 < (A : ℤ) := by linarith
  have hW : 48 * ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 18576 * (q : ℤ) ^ 3 + 16530 * (q : ℤ) ^ 2 + 6497 * (q : ℤ) + 952)) = 0 := by
    linear_combination hj - (7776 * (q : ℤ) ^ 4 + 18576 * (q : ℤ) ^ 3 + 16530 * (q : ℤ) ^ 2 + 6497 * (q : ℤ) + 952) * h1
  have hV : 48 * ((A : ℤ) - ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 18576 * (q : ℤ) ^ 3 + 16530 * (q : ℤ) ^ 2 + 6497 * (q : ℤ) + 952))) = 10368 * (q : ℤ) ^ 2 + 14112 * (q : ℤ) + 4800 := by
    linear_combination (1 + (7776 * (q : ℤ) ^ 4 + 18576 * (q : ℤ) ^ 3 + 16530 * (q : ℤ) ^ 2 + 6497 * (q : ℤ) + 952)) * h1 - hj
  have hW0 : (0 : ℤ) ≤ 0 := by linarith
  have hV0 : (0 : ℤ) < 10368 * (q : ℤ) ^ 2 + 14112 * (q : ℤ) + 4800 := by linarith
  exact ((Int.ediv_emod_unique (r := (B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 18576 * (q : ℤ) ^ 3 + 16530 * (q : ℤ) ^ 2 + 6497 * (q : ℤ) + 952)) (q := 7776 * (q : ℤ) ^ 4 + 18576 * (q : ℤ) ^ 3 + 16530 * (q : ℤ) ^ 2 + 6497 * (q : ℤ) + 952) hpos).2
    ⟨by ring, by linarith, by linarith⟩).1

set_option maxRecDepth 20000 in
lemma val7 (q : ℕ) : (a (12 * q + 7) : ℤ) = 7776 * (q : ℤ) ^ 4 + 21168 * (q : ℤ) ^ 3 + 21498 * (q : ℤ) ^ 2 + 9657 * (q : ℤ) + 1619 := by
  have hS : S (12 * q + 7) = T (12 * q + 7 + 2) := rfl
  obtain ⟨h1, h2, h3⟩ := closed (12 * q + 7 + 2)
  have hj := h3
  clear h2 h3
  unfold a
  rw [hS]
  generalize (T (12 * q + 7 + 2)).esymm 1 = A at h1 ⊢ hj
  generalize (T (12 * q + 7 + 2)).esymm 3 = B at hj ⊢
  push_cast at h1 hj ⊢
  have hA : 48 * (A : ℤ) = 10368 * (q : ℤ) ^ 2 + 15840 * (q : ℤ) + 6048 := by linear_combination h1
  have hq1 : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
  have hq2 : (0 : ℤ) ≤ (q : ℤ) ^ 2 := pow_nonneg hq1 2
  have hq3 : (0 : ℤ) ≤ (q : ℤ) ^ 3 := pow_nonneg hq1 3
  have hq4 : (0 : ℤ) ≤ (q : ℤ) ^ 4 := pow_nonneg hq1 4
  have hP : (0 : ℤ) < 10368 * (q : ℤ) ^ 2 + 15840 * (q : ℤ) + 6048 := by linarith
  have hpos : 0 < (A : ℤ) := by linarith
  have hW : 48 * ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 21168 * (q : ℤ) ^ 3 + 21498 * (q : ℤ) ^ 2 + 9657 * (q : ℤ) + 1619)) = 3456 * (q : ℤ) ^ 2 + 5280 * (q : ℤ) + 2016 := by
    linear_combination hj - (7776 * (q : ℤ) ^ 4 + 21168 * (q : ℤ) ^ 3 + 21498 * (q : ℤ) ^ 2 + 9657 * (q : ℤ) + 1619) * h1
  have hV : 48 * ((A : ℤ) - ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 21168 * (q : ℤ) ^ 3 + 21498 * (q : ℤ) ^ 2 + 9657 * (q : ℤ) + 1619))) = 6912 * (q : ℤ) ^ 2 + 10560 * (q : ℤ) + 4032 := by
    linear_combination (1 + (7776 * (q : ℤ) ^ 4 + 21168 * (q : ℤ) ^ 3 + 21498 * (q : ℤ) ^ 2 + 9657 * (q : ℤ) + 1619)) * h1 - hj
  have hW0 : (0 : ℤ) ≤ 3456 * (q : ℤ) ^ 2 + 5280 * (q : ℤ) + 2016 := by linarith
  have hV0 : (0 : ℤ) < 6912 * (q : ℤ) ^ 2 + 10560 * (q : ℤ) + 4032 := by linarith
  exact ((Int.ediv_emod_unique (r := (B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 21168 * (q : ℤ) ^ 3 + 21498 * (q : ℤ) ^ 2 + 9657 * (q : ℤ) + 1619)) (q := 7776 * (q : ℤ) ^ 4 + 21168 * (q : ℤ) ^ 3 + 21498 * (q : ℤ) ^ 2 + 9657 * (q : ℤ) + 1619) hpos).2
    ⟨by ring, by linarith, by linarith⟩).1

set_option maxRecDepth 20000 in
lemma val8 (q : ℕ) : (a (12 * q + 8) : ℤ) = 7776 * (q : ℤ) ^ 4 + 23760 * (q : ℤ) ^ 3 + 27114 * (q : ℤ) ^ 2 + 13699 * (q : ℤ) + 2586 := by
  have hS : S (12 * q + 8) = T (12 * q + 8 + 2) := rfl
  obtain ⟨h1, h2, h3⟩ := closed (12 * q + 8 + 2)
  have hj := h3
  clear h2 h3
  unfold a
  rw [hS]
  generalize (T (12 * q + 8 + 2)).esymm 1 = A at h1 ⊢ hj
  generalize (T (12 * q + 8 + 2)).esymm 3 = B at hj ⊢
  push_cast at h1 hj ⊢
  have hA : 48 * (A : ℤ) = 10368 * (q : ℤ) ^ 2 + 17568 * (q : ℤ) + 7440 := by linear_combination h1
  have hq1 : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
  have hq2 : (0 : ℤ) ≤ (q : ℤ) ^ 2 := pow_nonneg hq1 2
  have hq3 : (0 : ℤ) ≤ (q : ℤ) ^ 3 := pow_nonneg hq1 3
  have hq4 : (0 : ℤ) ≤ (q : ℤ) ^ 4 := pow_nonneg hq1 4
  have hP : (0 : ℤ) < 10368 * (q : ℤ) ^ 2 + 17568 * (q : ℤ) + 7440 := by linarith
  have hpos : 0 < (A : ℤ) := by linarith
  have hW : 48 * ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 23760 * (q : ℤ) ^ 3 + 27114 * (q : ℤ) ^ 2 + 13699 * (q : ℤ) + 2586)) = 0 := by
    linear_combination hj - (7776 * (q : ℤ) ^ 4 + 23760 * (q : ℤ) ^ 3 + 27114 * (q : ℤ) ^ 2 + 13699 * (q : ℤ) + 2586) * h1
  have hV : 48 * ((A : ℤ) - ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 23760 * (q : ℤ) ^ 3 + 27114 * (q : ℤ) ^ 2 + 13699 * (q : ℤ) + 2586))) = 10368 * (q : ℤ) ^ 2 + 17568 * (q : ℤ) + 7440 := by
    linear_combination (1 + (7776 * (q : ℤ) ^ 4 + 23760 * (q : ℤ) ^ 3 + 27114 * (q : ℤ) ^ 2 + 13699 * (q : ℤ) + 2586)) * h1 - hj
  have hW0 : (0 : ℤ) ≤ 0 := by linarith
  have hV0 : (0 : ℤ) < 10368 * (q : ℤ) ^ 2 + 17568 * (q : ℤ) + 7440 := by linarith
  exact ((Int.ediv_emod_unique (r := (B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 23760 * (q : ℤ) ^ 3 + 27114 * (q : ℤ) ^ 2 + 13699 * (q : ℤ) + 2586)) (q := 7776 * (q : ℤ) ^ 4 + 23760 * (q : ℤ) ^ 3 + 27114 * (q : ℤ) ^ 2 + 13699 * (q : ℤ) + 2586) hpos).2
    ⟨by ring, by linarith, by linarith⟩).1

set_option maxRecDepth 20000 in
lemma val9 (q : ℕ) : (a (12 * q + 9) : ℤ) = 7776 * (q : ℤ) ^ 4 + 26352 * (q : ℤ) ^ 3 + 33378 * (q : ℤ) ^ 2 + 18731 * (q : ℤ) + 3930 := by
  have hS : S (12 * q + 9) = T (12 * q + 9 + 2) := rfl
  obtain ⟨h1, h2, h3⟩ := closed (12 * q + 9 + 2)
  have hj := h3
  clear h2 h3
  unfold a
  rw [hS]
  generalize (T (12 * q + 9 + 2)).esymm 1 = A at h1 ⊢ hj
  generalize (T (12 * q + 9 + 2)).esymm 3 = B at hj ⊢
  push_cast at h1 hj ⊢
  have hA : 48 * (A : ℤ) = 10368 * (q : ℤ) ^ 2 + 19296 * (q : ℤ) + 8976 := by linear_combination h1
  have hq1 : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
  have hq2 : (0 : ℤ) ≤ (q : ℤ) ^ 2 := pow_nonneg hq1 2
  have hq3 : (0 : ℤ) ≤ (q : ℤ) ^ 3 := pow_nonneg hq1 3
  have hq4 : (0 : ℤ) ≤ (q : ℤ) ^ 4 := pow_nonneg hq1 4
  have hP : (0 : ℤ) < 10368 * (q : ℤ) ^ 2 + 19296 * (q : ℤ) + 8976 := by linarith
  have hpos : 0 < (A : ℤ) := by linarith
  have hW : 48 * ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 26352 * (q : ℤ) ^ 3 + 33378 * (q : ℤ) ^ 2 + 18731 * (q : ℤ) + 3930)) = 0 := by
    linear_combination hj - (7776 * (q : ℤ) ^ 4 + 26352 * (q : ℤ) ^ 3 + 33378 * (q : ℤ) ^ 2 + 18731 * (q : ℤ) + 3930) * h1
  have hV : 48 * ((A : ℤ) - ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 26352 * (q : ℤ) ^ 3 + 33378 * (q : ℤ) ^ 2 + 18731 * (q : ℤ) + 3930))) = 10368 * (q : ℤ) ^ 2 + 19296 * (q : ℤ) + 8976 := by
    linear_combination (1 + (7776 * (q : ℤ) ^ 4 + 26352 * (q : ℤ) ^ 3 + 33378 * (q : ℤ) ^ 2 + 18731 * (q : ℤ) + 3930)) * h1 - hj
  have hW0 : (0 : ℤ) ≤ 0 := by linarith
  have hV0 : (0 : ℤ) < 10368 * (q : ℤ) ^ 2 + 19296 * (q : ℤ) + 8976 := by linarith
  exact ((Int.ediv_emod_unique (r := (B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 26352 * (q : ℤ) ^ 3 + 33378 * (q : ℤ) ^ 2 + 18731 * (q : ℤ) + 3930)) (q := 7776 * (q : ℤ) ^ 4 + 26352 * (q : ℤ) ^ 3 + 33378 * (q : ℤ) ^ 2 + 18731 * (q : ℤ) + 3930) hpos).2
    ⟨by ring, by linarith, by linarith⟩).1

set_option maxRecDepth 20000 in
lemma val10 (q : ℕ) : (a (12 * q + 10) : ℤ) = 7776 * (q : ℤ) ^ 4 + 28944 * (q : ℤ) ^ 3 + 40290 * (q : ℤ) ^ 2 + 24861 * (q : ℤ) + 5738 := by
  have hS : S (12 * q + 10) = T (12 * q + 10 + 2) := rfl
  obtain ⟨h1, h2, h3⟩ := closed (12 * q + 10 + 2)
  have hj := h3
  clear h2 h3
  unfold a
  rw [hS]
  generalize (T (12 * q + 10 + 2)).esymm 1 = A at h1 ⊢ hj
  generalize (T (12 * q + 10 + 2)).esymm 3 = B at hj ⊢
  push_cast at h1 hj ⊢
  have hA : 48 * (A : ℤ) = 10368 * (q : ℤ) ^ 2 + 21024 * (q : ℤ) + 10656 := by linear_combination h1
  have hq1 : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
  have hq2 : (0 : ℤ) ≤ (q : ℤ) ^ 2 := pow_nonneg hq1 2
  have hq3 : (0 : ℤ) ≤ (q : ℤ) ^ 3 := pow_nonneg hq1 3
  have hq4 : (0 : ℤ) ≤ (q : ℤ) ^ 4 := pow_nonneg hq1 4
  have hP : (0 : ℤ) < 10368 * (q : ℤ) ^ 2 + 21024 * (q : ℤ) + 10656 := by linarith
  have hpos : 0 < (A : ℤ) := by linarith
  have hW : 48 * ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 28944 * (q : ℤ) ^ 3 + 40290 * (q : ℤ) ^ 2 + 24861 * (q : ℤ) + 5738)) = 3456 * (q : ℤ) ^ 2 + 7008 * (q : ℤ) + 3552 := by
    linear_combination hj - (7776 * (q : ℤ) ^ 4 + 28944 * (q : ℤ) ^ 3 + 40290 * (q : ℤ) ^ 2 + 24861 * (q : ℤ) + 5738) * h1
  have hV : 48 * ((A : ℤ) - ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 28944 * (q : ℤ) ^ 3 + 40290 * (q : ℤ) ^ 2 + 24861 * (q : ℤ) + 5738))) = 6912 * (q : ℤ) ^ 2 + 14016 * (q : ℤ) + 7104 := by
    linear_combination (1 + (7776 * (q : ℤ) ^ 4 + 28944 * (q : ℤ) ^ 3 + 40290 * (q : ℤ) ^ 2 + 24861 * (q : ℤ) + 5738)) * h1 - hj
  have hW0 : (0 : ℤ) ≤ 3456 * (q : ℤ) ^ 2 + 7008 * (q : ℤ) + 3552 := by linarith
  have hV0 : (0 : ℤ) < 6912 * (q : ℤ) ^ 2 + 14016 * (q : ℤ) + 7104 := by linarith
  exact ((Int.ediv_emod_unique (r := (B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 28944 * (q : ℤ) ^ 3 + 40290 * (q : ℤ) ^ 2 + 24861 * (q : ℤ) + 5738)) (q := 7776 * (q : ℤ) ^ 4 + 28944 * (q : ℤ) ^ 3 + 40290 * (q : ℤ) ^ 2 + 24861 * (q : ℤ) + 5738) hpos).2
    ⟨by ring, by linarith, by linarith⟩).1

set_option maxRecDepth 20000 in
lemma val11 (q : ℕ) : (a (12 * q + 11) : ℤ) = 7776 * (q : ℤ) ^ 4 + 31536 * (q : ℤ) ^ 3 + 47850 * (q : ℤ) ^ 2 + 32197 * (q : ℤ) + 8107 := by
  have hS : S (12 * q + 11) = T (12 * q + 11 + 2) := rfl
  obtain ⟨h1, h2, h3⟩ := closed (12 * q + 11 + 2)
  have hj := h3
  clear h2 h3
  unfold a
  rw [hS]
  generalize (T (12 * q + 11 + 2)).esymm 1 = A at h1 ⊢ hj
  generalize (T (12 * q + 11 + 2)).esymm 3 = B at hj ⊢
  push_cast at h1 hj ⊢
  have hA : 48 * (A : ℤ) = 10368 * (q : ℤ) ^ 2 + 22752 * (q : ℤ) + 12480 := by linear_combination h1
  have hq1 : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
  have hq2 : (0 : ℤ) ≤ (q : ℤ) ^ 2 := pow_nonneg hq1 2
  have hq3 : (0 : ℤ) ≤ (q : ℤ) ^ 3 := pow_nonneg hq1 3
  have hq4 : (0 : ℤ) ≤ (q : ℤ) ^ 4 := pow_nonneg hq1 4
  have hP : (0 : ℤ) < 10368 * (q : ℤ) ^ 2 + 22752 * (q : ℤ) + 12480 := by linarith
  have hpos : 0 < (A : ℤ) := by linarith
  have hW : 48 * ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 31536 * (q : ℤ) ^ 3 + 47850 * (q : ℤ) ^ 2 + 32197 * (q : ℤ) + 8107)) = 0 := by
    linear_combination hj - (7776 * (q : ℤ) ^ 4 + 31536 * (q : ℤ) ^ 3 + 47850 * (q : ℤ) ^ 2 + 32197 * (q : ℤ) + 8107) * h1
  have hV : 48 * ((A : ℤ) - ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 31536 * (q : ℤ) ^ 3 + 47850 * (q : ℤ) ^ 2 + 32197 * (q : ℤ) + 8107))) = 10368 * (q : ℤ) ^ 2 + 22752 * (q : ℤ) + 12480 := by
    linear_combination (1 + (7776 * (q : ℤ) ^ 4 + 31536 * (q : ℤ) ^ 3 + 47850 * (q : ℤ) ^ 2 + 32197 * (q : ℤ) + 8107)) * h1 - hj
  have hW0 : (0 : ℤ) ≤ 0 := by linarith
  have hV0 : (0 : ℤ) < 10368 * (q : ℤ) ^ 2 + 22752 * (q : ℤ) + 12480 := by linarith
  exact ((Int.ediv_emod_unique (r := (B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 31536 * (q : ℤ) ^ 3 + 47850 * (q : ℤ) ^ 2 + 32197 * (q : ℤ) + 8107)) (q := 7776 * (q : ℤ) ^ 4 + 31536 * (q : ℤ) ^ 3 + 47850 * (q : ℤ) ^ 2 + 32197 * (q : ℤ) + 8107) hpos).2
    ⟨by ring, by linarith, by linarith⟩).1

set_option maxRecDepth 20000 in
lemma val12 (q : ℕ) : (a (12 * q + 12) : ℤ) = 7776 * (q : ℤ) ^ 4 + 34128 * (q : ℤ) ^ 3 + 56058 * (q : ℤ) ^ 2 + 40847 * (q : ℤ) + 11141 := by
  have hS : S (12 * q + 12) = T (12 * q + 12 + 2) := rfl
  obtain ⟨h1, h2, h3⟩ := closed (12 * q + 12 + 2)
  have hj := h3
  clear h2 h3
  unfold a
  rw [hS]
  generalize (T (12 * q + 12 + 2)).esymm 1 = A at h1 ⊢ hj
  generalize (T (12 * q + 12 + 2)).esymm 3 = B at hj ⊢
  push_cast at h1 hj ⊢
  have hA : 48 * (A : ℤ) = 10368 * (q : ℤ) ^ 2 + 24480 * (q : ℤ) + 14448 := by linear_combination h1
  have hq1 : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
  have hq2 : (0 : ℤ) ≤ (q : ℤ) ^ 2 := pow_nonneg hq1 2
  have hq3 : (0 : ℤ) ≤ (q : ℤ) ^ 3 := pow_nonneg hq1 3
  have hq4 : (0 : ℤ) ≤ (q : ℤ) ^ 4 := pow_nonneg hq1 4
  have hP : (0 : ℤ) < 10368 * (q : ℤ) ^ 2 + 24480 * (q : ℤ) + 14448 := by linarith
  have hpos : 0 < (A : ℤ) := by linarith
  have hW : 48 * ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 34128 * (q : ℤ) ^ 3 + 56058 * (q : ℤ) ^ 2 + 40847 * (q : ℤ) + 11141)) = 0 := by
    linear_combination hj - (7776 * (q : ℤ) ^ 4 + 34128 * (q : ℤ) ^ 3 + 56058 * (q : ℤ) ^ 2 + 40847 * (q : ℤ) + 11141) * h1
  have hV : 48 * ((A : ℤ) - ((B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 34128 * (q : ℤ) ^ 3 + 56058 * (q : ℤ) ^ 2 + 40847 * (q : ℤ) + 11141))) = 10368 * (q : ℤ) ^ 2 + 24480 * (q : ℤ) + 14448 := by
    linear_combination (1 + (7776 * (q : ℤ) ^ 4 + 34128 * (q : ℤ) ^ 3 + 56058 * (q : ℤ) ^ 2 + 40847 * (q : ℤ) + 11141)) * h1 - hj
  have hW0 : (0 : ℤ) ≤ 0 := by linarith
  have hV0 : (0 : ℤ) < 10368 * (q : ℤ) ^ 2 + 24480 * (q : ℤ) + 14448 := by linarith
  exact ((Int.ediv_emod_unique (r := (B : ℤ) - A * (7776 * (q : ℤ) ^ 4 + 34128 * (q : ℤ) ^ 3 + 56058 * (q : ℤ) ^ 2 + 40847 * (q : ℤ) + 11141)) (q := 7776 * (q : ℤ) ^ 4 + 34128 * (q : ℤ) ^ 3 + 56058 * (q : ℤ) ^ 2 + 40847 * (q : ℤ) + 11141) hpos).2
    ⟨by ring, by linarith, by linarith⟩).1

lemma va1 : a 1 = 5 := by
  have h := val1 0
  norm_num at h
  exact_mod_cast h

lemma va2 : a 2 = 31 := by
  have h := val2 0
  norm_num at h
  exact_mod_cast h

lemma va3 : a 3 = 101 := by
  have h := val3 0
  norm_num at h
  exact_mod_cast h

lemma va4 : a 4 = 248 := by
  have h := val4 0
  norm_num at h
  exact_mod_cast h

lemma va5 : a 5 = 515 := by
  have h := val5 0
  norm_num at h
  exact_mod_cast h

lemma va6 : a 6 = 952 := by
  have h := val6 0
  norm_num at h
  exact_mod_cast h

lemma va7 : a 7 = 1619 := by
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


lemma esymm_cast (s : Multiset ℕ) (k : ℕ) :
    (s.map (fun i : ℕ => (i : ℤ))).esymm k = ((s.esymm k : ℕ) : ℤ) := by
  simp only [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map, Function.comp,
    Nat.cast_multiset_sum, Nat.cast_multiset_prod]

lemma S_bridge (n : ℕ) : OMA.S_oeis_a024399.S n = (S n).map (fun i : ℕ => (i : ℤ)) := by
  unfold OMA.S_oeis_a024399.S S
  rw [Multiset.map_map]
  refine Multiset.map_congr rfl (fun i _ => ?_)
  simp

lemma a_bridge (n : ℕ) : OMA.S_oeis_a024399.a n = ((a n : ℕ) : ℤ) := by
  unfold OMA.S_oeis_a024399.a a
  rw [S_bridge, esymm_cast, esymm_cast]
  rw [show ((((S n).esymm 1 : ℕ) : ℤ) : ℚ) = (((S n).esymm 1 : ℕ) : ℚ) by push_cast; rfl,
    Rat.floor_intCast_div_natCast, Int.natCast_div]

lemma va0 : a 0 = 0 := by
  decide

end OMA.P024399

theorem OMA.solution : type_of% @OMA.S_oeis_a024399.main := by
  have hfun : OMA.S_oeis_a024399.a = fun n => ((OMA.P024399.a n : ℕ) : ℤ) :=
    funext OMA.P024399.a_bridge
  have part1 := OMA.P024399.rec
  refine ⟨?_, ?_⟩
  · intro n hn
    simp only [OMA.P024399.a_bridge]
    exact part1 n hn
  rw [hfun]
  have key : -(PowerSeries.C (1 : ℤ) * PowerSeries.mk (fun n => ((OMA.P024399.a n : ℕ) : ℤ)))
      + (PowerSeries.C (4 : ℤ) * (PowerSeries.mk (fun n => ((OMA.P024399.a n : ℕ) : ℤ)) * PowerSeries.X ^ 1))
      - (PowerSeries.C (6 : ℤ) * (PowerSeries.mk (fun n => ((OMA.P024399.a n : ℕ) : ℤ)) * PowerSeries.X ^ 2))
      + (PowerSeries.C (5 : ℤ) * (PowerSeries.mk (fun n => ((OMA.P024399.a n : ℕ) : ℤ)) * PowerSeries.X ^ 3))
      - (PowerSeries.C (5 : ℤ) * (PowerSeries.mk (fun n => ((OMA.P024399.a n : ℕ) : ℤ)) * PowerSeries.X ^ 4))
      + (PowerSeries.C (6 : ℤ) * (PowerSeries.mk (fun n => ((OMA.P024399.a n : ℕ) : ℤ)) * PowerSeries.X ^ 5))
      - (PowerSeries.C (4 : ℤ) * (PowerSeries.mk (fun n => ((OMA.P024399.a n : ℕ) : ℤ)) * PowerSeries.X ^ 6))
      + (PowerSeries.C (1 : ℤ) * (PowerSeries.mk (fun n => ((OMA.P024399.a n : ℕ) : ℤ)) * PowerSeries.X ^ 7))
      - (-(PowerSeries.X ^ 1 * PowerSeries.C (5 : ℤ))
      - (PowerSeries.X ^ 2 * PowerSeries.C (11 : ℤ))
      - (PowerSeries.X ^ 3 * PowerSeries.C (7 : ℤ))
      - (PowerSeries.X ^ 4 * PowerSeries.C (5 : ℤ))
      + (PowerSeries.X ^ 5 * PowerSeries.C (1 : ℤ))) = 0 := by
    ext n
    simp only [map_add, map_sub, map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
      PowerSeries.coeff_mk, PowerSeries.coeff_mul_C, PowerSeries.coeff_X_pow, PowerSeries.coeff_X,
      PowerSeries.coeff_C, map_zero]
    rcases Nat.lt_or_ge n 8 with hlt | hge
    · interval_cases n <;> norm_num [OMA.P024399.va0, OMA.P024399.va1, OMA.P024399.va2, OMA.P024399.va3, OMA.P024399.va4, OMA.P024399.va5, OMA.P024399.va6, OMA.P024399.va7]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
      have h := part1 (m + 8) (by omega)
      have z1 : ¬ (m + 8 = 1) := by omega
      have z2 : ¬ (m + 8 = 2) := by omega
      have z3 : ¬ (m + 8 = 3) := by omega
      have z4 : ¬ (m + 8 = 4) := by omega
      have z5 : ¬ (m + 8 = 5) := by omega
      have w1 : 1 ≤ m + 8 := by omega
      have w2 : 2 ≤ m + 8 := by omega
      have w3 : 3 ≤ m + 8 := by omega
      have w4 : 4 ≤ m + 8 := by omega
      have w5 : 5 ≤ m + 8 := by omega
      have w6 : 6 ≤ m + 8 := by omega
      have w7 : 7 ≤ m + 8 := by omega
      simp only [z1, z2, z3, z4, z5, w1, w2, w3, w4, w5, w6, w7, if_true, if_false, zero_mul, mul_zero, add_zero, sub_zero]
      linear_combination (-1) * h
  simp only [map_ofNat, map_one] at key
  linear_combination key
