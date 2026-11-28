import OMAStatements.S_oeis_a025181
import Mathlib

namespace OMA.Walk

/-- Walks from x to y with n steps in {-1,0,1}, the first k steps being ±1. -/
def Wk (k : ℕ) (x y : ℤ) (n : ℕ) : Set (Fin (n + 1) → ℤ) :=
  {s | (∀ i : Fin (n + 1), i.val = 0 → s i = x) ∧
       (∀ i : Fin (n + 1), i.val = n → s i = y) ∧
       (∀ i j : Fin (n + 1), j.val = i.val + 1 → j.val ≤ k → |s j - s i| = 1) ∧
       (∀ i j : Fin (n + 1), j.val = i.val + 1 → k < j.val → |s j - s i| ≤ 1)}

/-- The admissible first steps. -/
def stepOK (k : ℕ) (d : ℤ) : Prop := if k = 0 then |d| ≤ 1 else |d| = 1

lemma mem_succ (k : ℕ) (x y : ℤ) (n : ℕ) (s : Fin (n + 2) → ℤ) :
    s ∈ Wk k x y (n + 1) ↔ s 0 = x ∧ stepOK k (s 1 - s 0) ∧ Fin.tail s ∈ Wk (k - 1) (s 1) y n := by
  constructor
  · rintro ⟨h0, hl, h1, h2⟩
    refine ⟨h0 0 rfl, ?_, ?_, ?_, ?_, ?_⟩
    · unfold stepOK
      split_ifs with hk
      · exact h2 0 1 (by simp) (by simp; omega)
      · exact h1 0 1 (by simp) (by simp; omega)
    · intro i hi
      have : i = 0 := Fin.ext hi
      subst this
      rfl
    · intro i hi
      exact hl i.succ (by simp [hi])
    · intro i j hij hjk
      exact h1 i.succ j.succ (by simp [hij]) (by simp; omega)
    · intro i j hij hjk
      by_cases hc : k < j.val + 1
      · exact h2 i.succ j.succ (by simp [hij]) (by simp; omega)
      · have := h1 i.succ j.succ (by simp [hij]) (by simp; omega)
        exact le_of_eq this
  · rintro ⟨h0, hs, ht0, htl, ht1, ht2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      have : i = 0 := Fin.ext hi
      subst this
      exact h0
    · intro i hi
      obtain ⟨i', rfl⟩ : ∃ i' : Fin (n + 1), i'.succ = i := by
        refine Fin.exists_succ_eq.mpr ?_
        intro h
        rw [h] at hi
        simp at hi
      exact htl i' (by simpa using hi)
    · intro i j hij hjk
      have hj0 : j ≠ 0 := by
        intro h
        rw [h] at hij
        simp at hij
      obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj0
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · have hj' : j' = 0 := by
          apply Fin.ext
          simpa using hij
        subst hj'
        unfold stepOK at hs
        rw [if_neg (by simp at hjk; omega)] at hs
        exact hs
      · exact ht1 i' j' (by simpa using hij) (by simp at hjk; omega)
    · intro i j hij hjk
      have hj0 : j ≠ 0 := by
        intro h
        rw [h] at hij
        simp at hij
      obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj0
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · have hj' : j' = 0 := by
          apply Fin.ext
          simpa using hij
        subst hj'
        unfold stepOK at hs
        split_ifs at hs with hk
        · exact hs
        · exact le_of_eq hs
      · have hij' : j'.val = i'.val + 1 := by simpa using hij
        by_cases hc : j'.val ≤ k - 1
        · exact le_of_eq (ht1 i' j' hij' hc)
        · exact ht2 i' j' hij' (by omega)

/-- Number of walks with n steps and displacement d whose first k steps are ±1. -/
def N : ℕ → ℕ → ℤ → ℕ
  | _, 0, d => if d = 0 then 1 else 0
  | 0, n + 1, d => N 0 n (d - 1) + N 0 n d + N 0 n (d + 1)
  | k + 1, n + 1, d => N k n (d - 1) + N k n (d + 1)

lemma N_zero (k : ℕ) (d : ℤ) : N k 0 d = if d = 0 then 1 else 0 := by
  cases k <;> rfl

lemma N_zero_succ (n : ℕ) (d : ℤ) : N 0 (n + 1) d = N 0 n (d - 1) + N 0 n d + N 0 n (d + 1) := rfl

lemma N_succ_succ (k n : ℕ) (d : ℤ) : N (k + 1) (n + 1) d = N k n (d - 1) + N k n (d + 1) := rfl

/-- Prepending a point. -/
def cons (x : ℤ) (n : ℕ) (t : Fin (n + 1) → ℤ) : Fin (n + 2) → ℤ := @Fin.cons (n + 1) (fun _ => ℤ) x t

lemma cons_zero (x : ℤ) (n : ℕ) (t : Fin (n + 1) → ℤ) : cons x n t 0 = x := rfl

lemma cons_one (x : ℤ) (n : ℕ) (t : Fin (n + 1) → ℤ) : cons x n t 1 = t 0 := rfl

lemma tail_cons (x : ℤ) (n : ℕ) (t : Fin (n + 1) → ℤ) : Fin.tail (cons x n t) = t := rfl

lemma cons_self_tail (n : ℕ) (s : Fin (n + 2) → ℤ) : cons (s 0) n (Fin.tail s) = s :=
  Fin.cons_self_tail s

lemma cons_inj (x : ℤ) (n : ℕ) : Function.Injective (cons x n) := by
  intro t t' h
  have := congrArg Fin.tail h
  rwa [tail_cons, tail_cons] at this

/-- The walks whose second point is x + δ. -/
lemma image_cons (k : ℕ) (x y δ : ℤ) (n : ℕ) (hδ : stepOK k δ) (s : Fin (n + 2) → ℤ) :
    s ∈ (cons x n) '' (Wk (k - 1) (x + δ) y n)
      ↔ s ∈ Wk k x y (n + 1) ∧ s 1 = x + δ := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht0 : t 0 = x + δ := ht.1 0 rfl
    have h1 : cons x n t 1 = x + δ := by
      rw [cons_one, ht0]
    refine ⟨(mem_succ k x y n _).mpr ⟨cons_zero x n t, ?_, ?_⟩, h1⟩
    · rw [h1, cons_zero]
      simpa using hδ
    · rw [h1, tail_cons]
      exact ht
  · rintro ⟨hs, h1⟩
    obtain ⟨h0, _, ht⟩ := (mem_succ k x y n s).mp hs
    refine ⟨Fin.tail s, ?_, ?_⟩
    · rw [h1] at ht
      exact ht
    · rw [← h0]
      exact cons_self_tail n s

/-- Finiteness and cardinality of the walk sets. -/
theorem cnt (n : ℕ) : ∀ (k : ℕ) (x y : ℤ), (Wk k x y n).Finite ∧ (Wk k x y n).ncard = N k n (y - x) := by
  induction n with
  | zero =>
    intro k x y
    by_cases hxy : x = y
    · subst hxy
      have h : Wk k x x 0 = {fun _ => x} := by
        ext s
        simp only [Set.mem_singleton_iff]
        constructor
        · rintro ⟨h0, _⟩
          funext i
          exact h0 i (by omega)
        · rintro rfl
          refine ⟨fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩ <;> intro i j hij <;> omega
      rw [h, N_zero]
      simp
    · have h : Wk k x y 0 = ∅ := by
        ext s
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨h0, hl, _⟩
        exact hxy ((h0 0 rfl).symm.trans (hl 0 rfl))
      rw [h, N_zero, if_neg (by omega)]
      simp
  | succ n ih =>
    intro k x y
    have hdisj : ∀ δ₁ δ₂ : ℤ, δ₁ ≠ δ₂ → ∀ (A B : Set (Fin (n + 1) → ℤ)),
        (∀ t ∈ A, t 0 = x + δ₁) → (∀ t ∈ B, t 0 = x + δ₂) →
        Disjoint ((cons x n) '' A)
          ((cons x n) '' B) := by
      intro δ₁ δ₂ hne A B hA hB
      rw [Set.disjoint_left]
      rintro s ⟨t, ht, rfl⟩ ⟨t', ht', h⟩
      have := cons_inj x n h
      subst this
      have h1 := hA _ ht
      have h2 := hB _ ht'
      omega
    have hW0 : ∀ (k' : ℕ) (δ : ℤ), ∀ t ∈ Wk k' (x + δ) y n, t 0 = x + δ := fun k' δ t ht => ht.1 0 rfl
    rcases k with _ | k
    · -- all three steps
      have hset : Wk 0 x y (n + 1) = (cons x n '' Wk 0 (x + (-1)) y n ∪ cons x n '' Wk 0 (x + 0) y n)
          ∪ cons x n '' Wk 0 (x + 1) y n := by
        ext s
        simp only [Set.mem_union]
        rw [image_cons 0 x y (-1) n (by simp [stepOK]), image_cons 0 x y 0 n (by simp [stepOK]),
          image_cons 0 x y 1 n (by simp [stepOK])]
        constructor
        · intro hs
          obtain ⟨h0, hst, _⟩ := (mem_succ 0 x y n s).mp hs
          unfold stepOK at hst
          rw [if_pos rfl, Int.abs_le_one_iff] at hst
          rcases hst with h | h | h
          · left; right
            exact ⟨hs, by omega⟩
          · right
            exact ⟨hs, by omega⟩
          · left; left
            exact ⟨hs, by omega⟩
        · rintro ((h | h) | h) <;> exact h.1
      obtain ⟨f1, c1⟩ := ih 0 (x + (-1)) y
      obtain ⟨f2, c2⟩ := ih 0 (x + 0) y
      obtain ⟨f3, c3⟩ := ih 0 (x + 1) y
      have d12 := hdisj (-1) 0 (by norm_num) _ _ (hW0 0 (-1)) (hW0 0 0)
      have d13 := hdisj (-1) 1 (by norm_num) _ _ (hW0 0 (-1)) (hW0 0 1)
      have d23 := hdisj 0 1 (by norm_num) _ _ (hW0 0 0) (hW0 0 1)
      have g1 := f1.image (cons x n)
      have g2 := f2.image (cons x n)
      have g3 := f3.image (cons x n)
      refine ⟨by rw [hset]; exact (g1.union g2).union g3, ?_⟩
      rw [hset, Set.ncard_union_eq (Set.disjoint_union_left.mpr ⟨d13, d23⟩) (g1.union g2) g3,
        Set.ncard_union_eq d12 g1 g2, Set.ncard_image_of_injective _ (cons_inj x n),
        Set.ncard_image_of_injective _ (cons_inj x n), Set.ncard_image_of_injective _ (cons_inj x n),
        c1, c2, c3, N_zero_succ]
      rw [show y - (x + -1) = y - x + 1 from by ring, show y - (x + 0) = y - x from by ring,
        show y - (x + 1) = y - x - 1 from by ring]
      ring
    · -- only ±1
      have hset : Wk (k + 1) x y (n + 1) = cons x n '' Wk k (x + (-1)) y n ∪ cons x n '' Wk k (x + 1) y n := by
        ext s
        simp only [Set.mem_union]
        have e1 := image_cons (k + 1) x y (-1) n (by simp [stepOK]) s
        have e2 := image_cons (k + 1) x y 1 n (by simp [stepOK]) s
        rw [Nat.add_sub_cancel] at e1 e2
        rw [e1, e2]
        constructor
        · intro hs
          obtain ⟨h0, hst, _⟩ := (mem_succ (k + 1) x y n s).mp hs
          unfold stepOK at hst
          rw [if_neg (by omega), abs_eq (by norm_num)] at hst
          rcases hst with h | h
          · right
            exact ⟨hs, by omega⟩
          · left
            exact ⟨hs, by omega⟩
        · rintro (h | h) <;> exact h.1
      obtain ⟨f1, c1⟩ := ih k (x + (-1)) y
      obtain ⟨f3, c3⟩ := ih k (x + 1) y
      have d13 := hdisj (-1) 1 (by norm_num) _ _ (hW0 k (-1)) (hW0 k 1)
      have g1 := f1.image (cons x n)
      have g3 := f3.image (cons x n)
      refine ⟨by rw [hset]; exact g1.union g3, ?_⟩
      rw [hset, Set.ncard_union_eq d13 g1 g3, Set.ncard_image_of_injective _ (cons_inj x n),
        Set.ncard_image_of_injective _ (cons_inj x n), c1, c3, N_succ_succ]
      rw [show y - (x + -1) = y - x + 1 from by ring, show y - (x + 1) = y - x - 1 from by ring]
      ring

lemma N0_symm (n : ℕ) : ∀ d : ℤ, N 0 n (-d) = N 0 n d := by
  induction n with
  | zero =>
    intro d
    rw [N_zero, N_zero]
    by_cases h : d = 0
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  | succ n ih =>
    intro d
    rw [N_zero_succ, N_zero_succ, show -d - 1 = -(d + 1) from by ring, show -d + 1 = -(d - 1) from by ring,
      ih, ih, ih]
    ring

/-- The three-term relation between neighbouring trinomial coefficients. -/
lemma Irel0 (n : ℕ) : ∀ d : ℤ, ((n : ℤ) + d + 1) * (N 0 n (d + 1) : ℤ) + d * (N 0 n d : ℤ)
    - ((n : ℤ) - d + 1) * (N 0 n (d - 1) : ℤ) = 0 := by
  induction n with
  | zero =>
    intro d
    rw [N_zero, N_zero, N_zero]
    by_cases h1 : d = -1
    · subst h1
      norm_num
    · by_cases h2 : d = 0
      · subst h2
        norm_num
      · by_cases h3 : d = 1
        · subst h3
          norm_num
        · rw [if_neg (by omega), if_neg h2, if_neg (by omega)]
          norm_num
  | succ n ih =>
    intro d
    rw [N_zero_succ, N_zero_succ, N_zero_succ, show d + 1 - 1 = d from by ring, show d - 1 + 1 = d from by ring]
    have h1 := ih (d + 1)
    have h2 := ih d
    have h3 := ih (d - 1)
    rw [show d + 1 - 1 = d from by ring] at h1
    rw [show d - 1 + 1 = d from by ring] at h3
    push_cast
    linear_combination h1 + h2 + h3

lemma Irel (n : ℕ) (d dm dp : ℤ) (h1 : d - 1 = dm) (h2 : d + 1 = dp) :
    ((n : ℤ) + d + 1) * (N 0 n dp : ℤ) + d * (N 0 n d : ℤ) - ((n : ℤ) - d + 1) * (N 0 n dm : ℤ) = 0 := by
  subst h1 h2
  exact Irel0 n d

lemma lvl (n : ℕ) (d dm dp : ℤ) (h1 : d - 1 = dm) (h2 : d + 1 = dp) :
    (N 0 (n + 1) d : ℤ) = N 0 n dm + N 0 n d + N 0 n dp := by
  subst h1 h2
  rw [N_zero_succ]
  push_cast
  ring

lemma lvlk (k n : ℕ) (d dm dp : ℤ) (h1 : d - 1 = dm) (h2 : d + 1 = dp) :
    (N (k + 1) (n + 1) d : ℤ) = N k n dm + N k n dp := by
  subst h1 h2
  rw [N_succ_succ]
  push_cast
  ring

lemma sym (n : ℕ) (d dn : ℤ) (h : -d = dn) : (N 0 n dn : ℤ) = N 0 n d := by
  subst h
  rw [N0_symm]


end OMA.Walk

namespace OMA.P025181

open OMA.Walk

lemma walks_eq (n : ℕ) : OMA.S_oeis_a025181.walks n = Wk 1 0 3 n := rfl

lemma a_eq (n : ℕ) : OMA.S_oeis_a025181.a n = (N 1 n 3 : ℤ) := by
  unfold OMA.S_oeis_a025181.a
  rw [walks_eq, (cnt n 1 0 3).2]
  norm_num

theorem rec0 : ∀ n : ℕ, 8 ≤ n → ((n : ℤ) + 3) * OMA.S_oeis_a025181.a n + (-5 * (n : ℤ) - 7) * OMA.S_oeis_a025181.a (n - 1) + (3 * (n : ℤ) - 7) * OMA.S_oeis_a025181.a (n - 2) + (11 * (n : ℤ) - 7) * OMA.S_oeis_a025181.a (n - 3) + 4 * (-(n : ℤ) + 6) * OMA.S_oeis_a025181.a (n - 4) + 6 * (-(n : ℤ) + 5) * OMA.S_oeis_a025181.a (n - 5)= 0 := by
  intro n hn
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 8 := ⟨n - 8, by omega⟩
  have e0_0 : OMA.S_oeis_a025181.a (M + 8) = (N 1 (M + 8) 3 : ℤ) := by
    rw [show M + 8 = M + 8 from by omega]
    exact a_eq (M + 8)
  have e0_1 : OMA.S_oeis_a025181.a (M + 8 - 1) = (N 1 (M + 7) 3 : ℤ) := by
    rw [show M + 8 - 1 = M + 7 from by omega]
    exact a_eq (M + 7)
  have e0_2 : OMA.S_oeis_a025181.a (M + 8 - 2) = (N 1 (M + 6) 3 : ℤ) := by
    rw [show M + 8 - 2 = M + 6 from by omega]
    exact a_eq (M + 6)
  have e0_3 : OMA.S_oeis_a025181.a (M + 8 - 3) = (N 1 (M + 5) 3 : ℤ) := by
    rw [show M + 8 - 3 = M + 5 from by omega]
    exact a_eq (M + 5)
  have e0_4 : OMA.S_oeis_a025181.a (M + 8 - 4) = (N 1 (M + 4) 3 : ℤ) := by
    rw [show M + 8 - 4 = M + 4 from by omega]
    exact a_eq (M + 4)
  have e0_5 : OMA.S_oeis_a025181.a (M + 8 - 5) = (N 1 (M + 3) 3 : ℤ) := by
    rw [show M + 8 - 5 = M + 3 from by omega]
    exact a_eq (M + 3)
  rw [e0_0, e0_1, e0_2, e0_3, e0_4, e0_5]
  have f0_0 : (N 1 (M + 8) 3 : ℤ) = (N 0 (M + 7) 2 : ℤ) + (N 0 (M + 7) 4 : ℤ) :=
    lvlk 0 (M + 7) 3 2 4 (by norm_num) (by norm_num)
  have f0_1 : (N 1 (M + 7) 3 : ℤ) = (N 0 (M + 6) 2 : ℤ) + (N 0 (M + 6) 4 : ℤ) :=
    lvlk 0 (M + 6) 3 2 4 (by norm_num) (by norm_num)
  have f0_2 : (N 0 (M + 7) 4 : ℤ) = (N 0 (M + 6) 3 : ℤ) + (N 0 (M + 6) 4 : ℤ) + (N 0 (M + 6) 5 : ℤ) :=
    lvl (M + 6) 4 3 5 (by norm_num) (by norm_num)
  have f0_3 : (N 0 (M + 7) 2 : ℤ) = (N 0 (M + 6) 1 : ℤ) + (N 0 (M + 6) 2 : ℤ) + (N 0 (M + 6) 3 : ℤ) :=
    lvl (M + 6) 2 1 3 (by norm_num) (by norm_num)
  have f0_4 : (N 1 (M + 6) 3 : ℤ) = (N 0 (M + 5) 2 : ℤ) + (N 0 (M + 5) 4 : ℤ) :=
    lvlk 0 (M + 5) 3 2 4 (by norm_num) (by norm_num)
  have f0_5 : (N 0 (M + 6) 5 : ℤ) = (N 0 (M + 5) 4 : ℤ) + (N 0 (M + 5) 5 : ℤ) + (N 0 (M + 5) 6 : ℤ) :=
    lvl (M + 5) 5 4 6 (by norm_num) (by norm_num)
  have f0_6 : (N 0 (M + 6) 4 : ℤ) = (N 0 (M + 5) 3 : ℤ) + (N 0 (M + 5) 4 : ℤ) + (N 0 (M + 5) 5 : ℤ) :=
    lvl (M + 5) 4 3 5 (by norm_num) (by norm_num)
  have f0_7 : (N 0 (M + 6) 3 : ℤ) = (N 0 (M + 5) 2 : ℤ) + (N 0 (M + 5) 3 : ℤ) + (N 0 (M + 5) 4 : ℤ) :=
    lvl (M + 5) 3 2 4 (by norm_num) (by norm_num)
  have f0_8 : (N 0 (M + 6) 2 : ℤ) = (N 0 (M + 5) 1 : ℤ) + (N 0 (M + 5) 2 : ℤ) + (N 0 (M + 5) 3 : ℤ) :=
    lvl (M + 5) 2 1 3 (by norm_num) (by norm_num)
  have f0_9 : (N 0 (M + 6) 1 : ℤ) = (N 0 (M + 5) 0 : ℤ) + (N 0 (M + 5) 1 : ℤ) + (N 0 (M + 5) 2 : ℤ) :=
    lvl (M + 5) 1 0 2 (by norm_num) (by norm_num)
  have f0_10 : (N 1 (M + 5) 3 : ℤ) = (N 0 (M + 4) 2 : ℤ) + (N 0 (M + 4) 4 : ℤ) :=
    lvlk 0 (M + 4) 3 2 4 (by norm_num) (by norm_num)
  have f0_11 : (N 0 (M + 5) 6 : ℤ) = (N 0 (M + 4) 5 : ℤ) + (N 0 (M + 4) 6 : ℤ) + (N 0 (M + 4) 7 : ℤ) :=
    lvl (M + 4) 6 5 7 (by norm_num) (by norm_num)
  have f0_12 : (N 0 (M + 5) 5 : ℤ) = (N 0 (M + 4) 4 : ℤ) + (N 0 (M + 4) 5 : ℤ) + (N 0 (M + 4) 6 : ℤ) :=
    lvl (M + 4) 5 4 6 (by norm_num) (by norm_num)
  have f0_13 : (N 0 (M + 5) 4 : ℤ) = (N 0 (M + 4) 3 : ℤ) + (N 0 (M + 4) 4 : ℤ) + (N 0 (M + 4) 5 : ℤ) :=
    lvl (M + 4) 4 3 5 (by norm_num) (by norm_num)
  have f0_14 : (N 0 (M + 5) 3 : ℤ) = (N 0 (M + 4) 2 : ℤ) + (N 0 (M + 4) 3 : ℤ) + (N 0 (M + 4) 4 : ℤ) :=
    lvl (M + 4) 3 2 4 (by norm_num) (by norm_num)
  have f0_15 : (N 0 (M + 5) 2 : ℤ) = (N 0 (M + 4) 1 : ℤ) + (N 0 (M + 4) 2 : ℤ) + (N 0 (M + 4) 3 : ℤ) :=
    lvl (M + 4) 2 1 3 (by norm_num) (by norm_num)
  have f0_16 : (N 0 (M + 5) 1 : ℤ) = (N 0 (M + 4) 0 : ℤ) + (N 0 (M + 4) 1 : ℤ) + (N 0 (M + 4) 2 : ℤ) :=
    lvl (M + 4) 1 0 2 (by norm_num) (by norm_num)
  have f0_17 : (N 0 (M + 5) 0 : ℤ) = (N 0 (M + 4) (-1) : ℤ) + (N 0 (M + 4) 0 : ℤ) + (N 0 (M + 4) 1 : ℤ) :=
    lvl (M + 4) 0 (-1) 1 (by norm_num) (by norm_num)
  have f0_18 : (N 1 (M + 4) 3 : ℤ) = (N 0 (M + 3) 2 : ℤ) + (N 0 (M + 3) 4 : ℤ) :=
    lvlk 0 (M + 3) 3 2 4 (by norm_num) (by norm_num)
  have f0_19 : (N 0 (M + 4) 7 : ℤ) = (N 0 (M + 3) 6 : ℤ) + (N 0 (M + 3) 7 : ℤ) + (N 0 (M + 3) 8 : ℤ) :=
    lvl (M + 3) 7 6 8 (by norm_num) (by norm_num)
  have f0_20 : (N 0 (M + 4) 6 : ℤ) = (N 0 (M + 3) 5 : ℤ) + (N 0 (M + 3) 6 : ℤ) + (N 0 (M + 3) 7 : ℤ) :=
    lvl (M + 3) 6 5 7 (by norm_num) (by norm_num)
  have f0_21 : (N 0 (M + 4) 4 : ℤ) = (N 0 (M + 3) 3 : ℤ) + (N 0 (M + 3) 4 : ℤ) + (N 0 (M + 3) 5 : ℤ) :=
    lvl (M + 3) 4 3 5 (by norm_num) (by norm_num)
  have f0_22 : (N 0 (M + 4) 3 : ℤ) = (N 0 (M + 3) 2 : ℤ) + (N 0 (M + 3) 3 : ℤ) + (N 0 (M + 3) 4 : ℤ) :=
    lvl (M + 3) 3 2 4 (by norm_num) (by norm_num)
  have f0_23 : (N 0 (M + 4) 2 : ℤ) = (N 0 (M + 3) 1 : ℤ) + (N 0 (M + 3) 2 : ℤ) + (N 0 (M + 3) 3 : ℤ) :=
    lvl (M + 3) 2 1 3 (by norm_num) (by norm_num)
  have f0_24 : (N 0 (M + 4) 0 : ℤ) = (N 0 (M + 3) (-1) : ℤ) + (N 0 (M + 3) 0 : ℤ) + (N 0 (M + 3) 1 : ℤ) :=
    lvl (M + 3) 0 (-1) 1 (by norm_num) (by norm_num)
  have f0_25 : (N 0 (M + 4) (-1) : ℤ) = (N 0 (M + 3) (-2) : ℤ) + (N 0 (M + 3) (-1) : ℤ) + (N 0 (M + 3) 0 : ℤ) :=
    lvl (M + 3) (-1) (-2) 0 (by norm_num) (by norm_num)
  have f0_26 : (N 1 (M + 3) 3 : ℤ) = (N 0 (M + 2) 2 : ℤ) + (N 0 (M + 2) 4 : ℤ) :=
    lvlk 0 (M + 2) 3 2 4 (by norm_num) (by norm_num)
  have f0_27 : (N 0 (M + 3) 8 : ℤ) = (N 0 (M + 2) 7 : ℤ) + (N 0 (M + 2) 8 : ℤ) + (N 0 (M + 2) 9 : ℤ) :=
    lvl (M + 2) 8 7 9 (by norm_num) (by norm_num)
  have f0_28 : (N 0 (M + 3) 7 : ℤ) = (N 0 (M + 2) 6 : ℤ) + (N 0 (M + 2) 7 : ℤ) + (N 0 (M + 2) 8 : ℤ) :=
    lvl (M + 2) 7 6 8 (by norm_num) (by norm_num)
  have f0_29 : (N 0 (M + 3) 6 : ℤ) = (N 0 (M + 2) 5 : ℤ) + (N 0 (M + 2) 6 : ℤ) + (N 0 (M + 2) 7 : ℤ) :=
    lvl (M + 2) 6 5 7 (by norm_num) (by norm_num)
  have f0_30 : (N 0 (M + 3) 5 : ℤ) = (N 0 (M + 2) 4 : ℤ) + (N 0 (M + 2) 5 : ℤ) + (N 0 (M + 2) 6 : ℤ) :=
    lvl (M + 2) 5 4 6 (by norm_num) (by norm_num)
  have f0_31 : (N 0 (M + 3) 4 : ℤ) = (N 0 (M + 2) 3 : ℤ) + (N 0 (M + 2) 4 : ℤ) + (N 0 (M + 2) 5 : ℤ) :=
    lvl (M + 2) 4 3 5 (by norm_num) (by norm_num)
  have f0_32 : (N 0 (M + 3) 3 : ℤ) = (N 0 (M + 2) 2 : ℤ) + (N 0 (M + 2) 3 : ℤ) + (N 0 (M + 2) 4 : ℤ) :=
    lvl (M + 2) 3 2 4 (by norm_num) (by norm_num)
  have f0_33 : (N 0 (M + 3) 2 : ℤ) = (N 0 (M + 2) 1 : ℤ) + (N 0 (M + 2) 2 : ℤ) + (N 0 (M + 2) 3 : ℤ) :=
    lvl (M + 2) 2 1 3 (by norm_num) (by norm_num)
  have f0_34 : (N 0 (M + 3) 1 : ℤ) = (N 0 (M + 2) 0 : ℤ) + (N 0 (M + 2) 1 : ℤ) + (N 0 (M + 2) 2 : ℤ) :=
    lvl (M + 2) 1 0 2 (by norm_num) (by norm_num)
  have f0_35 : (N 0 (M + 3) 0 : ℤ) = (N 0 (M + 2) (-1) : ℤ) + (N 0 (M + 2) 0 : ℤ) + (N 0 (M + 2) 1 : ℤ) :=
    lvl (M + 2) 0 (-1) 1 (by norm_num) (by norm_num)
  have f0_36 : (N 0 (M + 3) (-1) : ℤ) = (N 0 (M + 2) (-2) : ℤ) + (N 0 (M + 2) (-1) : ℤ) + (N 0 (M + 2) 0 : ℤ) :=
    lvl (M + 2) (-1) (-2) 0 (by norm_num) (by norm_num)
  have f0_37 : (N 0 (M + 3) (-2) : ℤ) = (N 0 (M + 2) (-3) : ℤ) + (N 0 (M + 2) (-2) : ℤ) + (N 0 (M + 2) (-1) : ℤ) :=
    lvl (M + 2) (-2) (-3) (-1) (by norm_num) (by norm_num)
  have f0_38 : (N 0 (M + 2) 9 : ℤ) = (N 0 (M + 1) 8 : ℤ) + (N 0 (M + 1) 9 : ℤ) + (N 0 (M + 1) 10 : ℤ) :=
    lvl (M + 1) 9 8 10 (by norm_num) (by norm_num)
  have f0_39 : (N 0 (M + 2) 8 : ℤ) = (N 0 (M + 1) 7 : ℤ) + (N 0 (M + 1) 8 : ℤ) + (N 0 (M + 1) 9 : ℤ) :=
    lvl (M + 1) 8 7 9 (by norm_num) (by norm_num)
  have f0_40 : (N 0 (M + 2) 7 : ℤ) = (N 0 (M + 1) 6 : ℤ) + (N 0 (M + 1) 7 : ℤ) + (N 0 (M + 1) 8 : ℤ) :=
    lvl (M + 1) 7 6 8 (by norm_num) (by norm_num)
  have f0_41 : (N 0 (M + 2) 5 : ℤ) = (N 0 (M + 1) 4 : ℤ) + (N 0 (M + 1) 5 : ℤ) + (N 0 (M + 1) 6 : ℤ) :=
    lvl (M + 1) 5 4 6 (by norm_num) (by norm_num)
  have f0_42 : (N 0 (M + 2) 4 : ℤ) = (N 0 (M + 1) 3 : ℤ) + (N 0 (M + 1) 4 : ℤ) + (N 0 (M + 1) 5 : ℤ) :=
    lvl (M + 1) 4 3 5 (by norm_num) (by norm_num)
  have f0_43 : (N 0 (M + 2) 3 : ℤ) = (N 0 (M + 1) 2 : ℤ) + (N 0 (M + 1) 3 : ℤ) + (N 0 (M + 1) 4 : ℤ) :=
    lvl (M + 1) 3 2 4 (by norm_num) (by norm_num)
  have f0_44 : (N 0 (M + 2) 2 : ℤ) = (N 0 (M + 1) 1 : ℤ) + (N 0 (M + 1) 2 : ℤ) + (N 0 (M + 1) 3 : ℤ) :=
    lvl (M + 1) 2 1 3 (by norm_num) (by norm_num)
  have f0_45 : (N 0 (M + 2) 1 : ℤ) = (N 0 (M + 1) 0 : ℤ) + (N 0 (M + 1) 1 : ℤ) + (N 0 (M + 1) 2 : ℤ) :=
    lvl (M + 1) 1 0 2 (by norm_num) (by norm_num)
  have f0_46 : (N 0 (M + 2) (-1) : ℤ) = (N 0 (M + 1) (-2) : ℤ) + (N 0 (M + 1) (-1) : ℤ) + (N 0 (M + 1) 0 : ℤ) :=
    lvl (M + 1) (-1) (-2) 0 (by norm_num) (by norm_num)
  have f0_47 : (N 0 (M + 2) (-2) : ℤ) = (N 0 (M + 1) (-3) : ℤ) + (N 0 (M + 1) (-2) : ℤ) + (N 0 (M + 1) (-1) : ℤ) :=
    lvl (M + 1) (-2) (-3) (-1) (by norm_num) (by norm_num)
  have f0_48 : (N 0 (M + 2) (-3) : ℤ) = (N 0 (M + 1) (-4) : ℤ) + (N 0 (M + 1) (-3) : ℤ) + (N 0 (M + 1) (-2) : ℤ) :=
    lvl (M + 1) (-3) (-4) (-2) (by norm_num) (by norm_num)
  have f0_49 : (N 0 (M + 1) 10 : ℤ) = (N 0 M 9 : ℤ) + (N 0 M 10 : ℤ) + (N 0 M 11 : ℤ) :=
    lvl M 10 9 11 (by norm_num) (by norm_num)
  have f0_50 : (N 0 (M + 1) 9 : ℤ) = (N 0 M 8 : ℤ) + (N 0 M 9 : ℤ) + (N 0 M 10 : ℤ) :=
    lvl M 9 8 10 (by norm_num) (by norm_num)
  have f0_51 : (N 0 (M + 1) 8 : ℤ) = (N 0 M 7 : ℤ) + (N 0 M 8 : ℤ) + (N 0 M 9 : ℤ) :=
    lvl M 8 7 9 (by norm_num) (by norm_num)
  have f0_52 : (N 0 (M + 1) 7 : ℤ) = (N 0 M 6 : ℤ) + (N 0 M 7 : ℤ) + (N 0 M 8 : ℤ) :=
    lvl M 7 6 8 (by norm_num) (by norm_num)
  have f0_53 : (N 0 (M + 1) 6 : ℤ) = (N 0 M 5 : ℤ) + (N 0 M 6 : ℤ) + (N 0 M 7 : ℤ) :=
    lvl M 6 5 7 (by norm_num) (by norm_num)
  have f0_54 : (N 0 (M + 1) 5 : ℤ) = (N 0 M 4 : ℤ) + (N 0 M 5 : ℤ) + (N 0 M 6 : ℤ) :=
    lvl M 5 4 6 (by norm_num) (by norm_num)
  have f0_55 : (N 0 (M + 1) 4 : ℤ) = (N 0 M 3 : ℤ) + (N 0 M 4 : ℤ) + (N 0 M 5 : ℤ) :=
    lvl M 4 3 5 (by norm_num) (by norm_num)
  have f0_56 : (N 0 (M + 1) 3 : ℤ) = (N 0 M 2 : ℤ) + (N 0 M 3 : ℤ) + (N 0 M 4 : ℤ) :=
    lvl M 3 2 4 (by norm_num) (by norm_num)
  have f0_57 : (N 0 (M + 1) 2 : ℤ) = (N 0 M 1 : ℤ) + (N 0 M 2 : ℤ) + (N 0 M 3 : ℤ) :=
    lvl M 2 1 3 (by norm_num) (by norm_num)
  have f0_58 : (N 0 (M + 1) 1 : ℤ) = (N 0 M 0 : ℤ) + (N 0 M 1 : ℤ) + (N 0 M 2 : ℤ) :=
    lvl M 1 0 2 (by norm_num) (by norm_num)
  have f0_59 : (N 0 (M + 1) 0 : ℤ) = (N 0 M (-1) : ℤ) + (N 0 M 0 : ℤ) + (N 0 M 1 : ℤ) :=
    lvl M 0 (-1) 1 (by norm_num) (by norm_num)
  have f0_60 : (N 0 (M + 1) (-1) : ℤ) = (N 0 M (-2) : ℤ) + (N 0 M (-1) : ℤ) + (N 0 M 0 : ℤ) :=
    lvl M (-1) (-2) 0 (by norm_num) (by norm_num)
  have f0_61 : (N 0 (M + 1) (-2) : ℤ) = (N 0 M (-3) : ℤ) + (N 0 M (-2) : ℤ) + (N 0 M (-1) : ℤ) :=
    lvl M (-2) (-3) (-1) (by norm_num) (by norm_num)
  have f0_62 : (N 0 (M + 1) (-3) : ℤ) = (N 0 M (-4) : ℤ) + (N 0 M (-3) : ℤ) + (N 0 M (-2) : ℤ) :=
    lvl M (-3) (-4) (-2) (by norm_num) (by norm_num)
  have f0_63 : (N 0 (M + 1) (-4) : ℤ) = (N 0 M (-5) : ℤ) + (N 0 M (-4) : ℤ) + (N 0 M (-3) : ℤ) :=
    lvl M (-4) (-5) (-3) (by norm_num) (by norm_num)
  have f0_64 : (N 0 M (-5) : ℤ) = (N 0 M 5 : ℤ) := sym M 5 (-5) (by norm_num)
  have f0_65 : (N 0 M (-4) : ℤ) = (N 0 M 4 : ℤ) := sym M 4 (-4) (by norm_num)
  have f0_66 : (N 0 M (-3) : ℤ) = (N 0 M 3 : ℤ) := sym M 3 (-3) (by norm_num)
  have f0_67 : (N 0 M (-2) : ℤ) = (N 0 M 2 : ℤ) := sym M 2 (-2) (by norm_num)
  have f0_68 : (N 0 M (-1) : ℤ) = (N 0 M 1 : ℤ) := sym M 1 (-1) (by norm_num)
  have i0_1 := Irel M 1 0 2 (by norm_num) (by norm_num)
  have i0_2 := Irel M 2 1 3 (by norm_num) (by norm_num)
  have i0_3 := Irel M 3 2 4 (by norm_num) (by norm_num)
  have i0_4 := Irel M 4 3 5 (by norm_num) (by norm_num)
  have i0_5 := Irel M 5 4 6 (by norm_num) (by norm_num)
  have i0_7 := Irel M 7 6 8 (by norm_num) (by norm_num)
  have i0_8 := Irel M 8 7 9 (by norm_num) (by norm_num)
  have i0_9 := Irel M 9 8 10 (by norm_num) (by norm_num)
  have i0_10 := Irel M 10 9 11 (by norm_num) (by norm_num)
  have hD : (1 : ℤ) ≠ 0 := by positivity
  refine (mul_eq_zero.mp ?_).resolve_left hD
  push_cast
  linear_combination (11 + (M : ℤ)) * f0_0 +
      (-47 - 5 * (M : ℤ)) * f0_1 +
      (11 + (M : ℤ)) * f0_2 +
      (11 + (M : ℤ)) * f0_3 +
      (17 + 3 * (M : ℤ)) * f0_4 +
      (11 + (M : ℤ)) * f0_5 +
      (-36 - 4 * (M : ℤ)) * f0_6 +
      (22 + 2 * (M : ℤ)) * f0_7 +
      (-36 - 4 * (M : ℤ)) * f0_8 +
      (11 + (M : ℤ)) * f0_9 +
      (81 + 11 * (M : ℤ)) * f0_10 +
      (11 + (M : ℤ)) * f0_11 +
      (-25 - 3 * (M : ℤ)) * f0_12 +
      (14 + 2 * (M : ℤ)) * f0_13 +
      (-50 - 6 * (M : ℤ)) * f0_14 +
      (14 + 2 * (M : ℤ)) * f0_15 +
      (-25 - 3 * (M : ℤ)) * f0_16 +
      (11 + (M : ℤ)) * f0_17 +
      (-8 - 4 * (M : ℤ)) * f0_18 +
      (11 + (M : ℤ)) * f0_19 +
      (-14 - 2 * (M : ℤ)) * f0_20 +
      (20 + 4 * (M : ℤ)) * f0_21 +
      (-22 - 2 * (M : ℤ)) * f0_22 +
      (20 + 4 * (M : ℤ)) * f0_23 +
      (-14 - 2 * (M : ℤ)) * f0_24 +
      (11 + (M : ℤ)) * f0_25 +
      (-18 - 6 * (M : ℤ)) * f0_26 +
      (11 + (M : ℤ)) * f0_27 +
      (-3 - (M : ℤ)) * f0_28 +
      (-3 - (M : ℤ)) * f0_29 +
      (6 + 2 * (M : ℤ)) * f0_30 +
      (-10 - 2 * (M : ℤ)) * f0_31 +
      (18 + 6 * (M : ℤ)) * f0_32 +
      (-10 - 2 * (M : ℤ)) * f0_33 +
      (6 + 2 * (M : ℤ)) * f0_34 +
      (-3 - (M : ℤ)) * f0_35 +
      (-3 - (M : ℤ)) * f0_36 +
      (11 + (M : ℤ)) * f0_37 +
      (11 + (M : ℤ)) * f0_38 +
      (8) * f0_39 +
      (5 - (M : ℤ)) * f0_40 +
      (-7 - (M : ℤ)) * f0_41 +
      (-4) * f0_42 +
      (-2 + 2 * (M : ℤ)) * f0_43 +
      (-4) * f0_44 +
      (-7 - (M : ℤ)) * f0_45 +
      (5 - (M : ℤ)) * f0_46 +
      (8) * f0_47 +
      (11 + (M : ℤ)) * f0_48 +
      (11 + (M : ℤ)) * f0_49 +
      (19 + (M : ℤ)) * f0_50 +
      (24) * f0_51 +
      (13 - (M : ℤ)) * f0_52 +
      (-2 - 2 * (M : ℤ)) * f0_53 +
      (-11 - (M : ℤ)) * f0_54 +
      (-13 + (M : ℤ)) * f0_55 +
      (-10 + 2 * (M : ℤ)) * f0_56 +
      (-13 + (M : ℤ)) * f0_57 +
      (-11 - (M : ℤ)) * f0_58 +
      (-2 - 2 * (M : ℤ)) * f0_59 +
      (13 - (M : ℤ)) * f0_60 +
      (24) * f0_61 +
      (19 + (M : ℤ)) * f0_62 +
      (11 + (M : ℤ)) * f0_63 +
      (11 + (M : ℤ)) * f0_64 +
      (30 + 2 * (M : ℤ)) * f0_65 +
      (54 + 2 * (M : ℤ)) * f0_66 +
      (56) * f0_67 +
      (35 - 3 * (M : ℤ)) * f0_68 +
      (4) * i0_1 +
      (5) * i0_2 +
      (2) * i0_3 +
      (-1) * i0_4 +
      (-2) * i0_5 +
      (2) * i0_7 +
      (3) * i0_8 +
      (2) * i0_9 +
      (1) * i0_10

theorem rec1 : ∀ n : ℕ, 5 ≤ n → -((n : ℤ) + 3) * ((n : ℤ) - 3) * (4 * (n : ℤ) ^ 2 - 12 * (n : ℤ) + 17) * OMA.S_oeis_a025181.a n + ((n : ℤ) - 1) * (8 * (n : ℤ) ^ 3 - 20 * (n : ℤ) ^ 2 + 30 * (n : ℤ) - 81) * OMA.S_oeis_a025181.a (n - 1) + 3 * ((n : ℤ) - 1) * ((n : ℤ) - 2) * (4 * (n : ℤ) ^ 2 - 4 * (n : ℤ) + 9) * OMA.S_oeis_a025181.a (n - 2)= 0 := by
  intro n hn
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 5 := ⟨n - 5, by omega⟩
  have e1_0 : OMA.S_oeis_a025181.a (M + 5) = (N 1 (M + 5) 3 : ℤ) := by
    rw [show M + 5 = M + 5 from by omega]
    exact a_eq (M + 5)
  have e1_1 : OMA.S_oeis_a025181.a (M + 5 - 1) = (N 1 (M + 4) 3 : ℤ) := by
    rw [show M + 5 - 1 = M + 4 from by omega]
    exact a_eq (M + 4)
  have e1_2 : OMA.S_oeis_a025181.a (M + 5 - 2) = (N 1 (M + 3) 3 : ℤ) := by
    rw [show M + 5 - 2 = M + 3 from by omega]
    exact a_eq (M + 3)
  rw [e1_0, e1_1, e1_2]
  have f1_0 : (N 1 (M + 5) 3 : ℤ) = (N 0 (M + 4) 2 : ℤ) + (N 0 (M + 4) 4 : ℤ) :=
    lvlk 0 (M + 4) 3 2 4 (by norm_num) (by norm_num)
  have f1_1 : (N 1 (M + 4) 3 : ℤ) = (N 0 (M + 3) 2 : ℤ) + (N 0 (M + 3) 4 : ℤ) :=
    lvlk 0 (M + 3) 3 2 4 (by norm_num) (by norm_num)
  have f1_2 : (N 0 (M + 4) 4 : ℤ) = (N 0 (M + 3) 3 : ℤ) + (N 0 (M + 3) 4 : ℤ) + (N 0 (M + 3) 5 : ℤ) :=
    lvl (M + 3) 4 3 5 (by norm_num) (by norm_num)
  have f1_3 : (N 0 (M + 4) 2 : ℤ) = (N 0 (M + 3) 1 : ℤ) + (N 0 (M + 3) 2 : ℤ) + (N 0 (M + 3) 3 : ℤ) :=
    lvl (M + 3) 2 1 3 (by norm_num) (by norm_num)
  have f1_4 : (N 1 (M + 3) 3 : ℤ) = (N 0 (M + 2) 2 : ℤ) + (N 0 (M + 2) 4 : ℤ) :=
    lvlk 0 (M + 2) 3 2 4 (by norm_num) (by norm_num)
  have f1_5 : (N 0 (M + 3) 5 : ℤ) = (N 0 (M + 2) 4 : ℤ) + (N 0 (M + 2) 5 : ℤ) + (N 0 (M + 2) 6 : ℤ) :=
    lvl (M + 2) 5 4 6 (by norm_num) (by norm_num)
  have f1_6 : (N 0 (M + 3) 4 : ℤ) = (N 0 (M + 2) 3 : ℤ) + (N 0 (M + 2) 4 : ℤ) + (N 0 (M + 2) 5 : ℤ) :=
    lvl (M + 2) 4 3 5 (by norm_num) (by norm_num)
  have f1_7 : (N 0 (M + 3) 3 : ℤ) = (N 0 (M + 2) 2 : ℤ) + (N 0 (M + 2) 3 : ℤ) + (N 0 (M + 2) 4 : ℤ) :=
    lvl (M + 2) 3 2 4 (by norm_num) (by norm_num)
  have f1_8 : (N 0 (M + 3) 2 : ℤ) = (N 0 (M + 2) 1 : ℤ) + (N 0 (M + 2) 2 : ℤ) + (N 0 (M + 2) 3 : ℤ) :=
    lvl (M + 2) 2 1 3 (by norm_num) (by norm_num)
  have f1_9 : (N 0 (M + 3) 1 : ℤ) = (N 0 (M + 2) 0 : ℤ) + (N 0 (M + 2) 1 : ℤ) + (N 0 (M + 2) 2 : ℤ) :=
    lvl (M + 2) 1 0 2 (by norm_num) (by norm_num)
  have f1_10 : (N 0 (M + 2) 6 : ℤ) = (N 0 (M + 1) 5 : ℤ) + (N 0 (M + 1) 6 : ℤ) + (N 0 (M + 1) 7 : ℤ) :=
    lvl (M + 1) 6 5 7 (by norm_num) (by norm_num)
  have f1_11 : (N 0 (M + 2) 5 : ℤ) = (N 0 (M + 1) 4 : ℤ) + (N 0 (M + 1) 5 : ℤ) + (N 0 (M + 1) 6 : ℤ) :=
    lvl (M + 1) 5 4 6 (by norm_num) (by norm_num)
  have f1_12 : (N 0 (M + 2) 4 : ℤ) = (N 0 (M + 1) 3 : ℤ) + (N 0 (M + 1) 4 : ℤ) + (N 0 (M + 1) 5 : ℤ) :=
    lvl (M + 1) 4 3 5 (by norm_num) (by norm_num)
  have f1_13 : (N 0 (M + 2) 3 : ℤ) = (N 0 (M + 1) 2 : ℤ) + (N 0 (M + 1) 3 : ℤ) + (N 0 (M + 1) 4 : ℤ) :=
    lvl (M + 1) 3 2 4 (by norm_num) (by norm_num)
  have f1_14 : (N 0 (M + 2) 2 : ℤ) = (N 0 (M + 1) 1 : ℤ) + (N 0 (M + 1) 2 : ℤ) + (N 0 (M + 1) 3 : ℤ) :=
    lvl (M + 1) 2 1 3 (by norm_num) (by norm_num)
  have f1_15 : (N 0 (M + 2) 1 : ℤ) = (N 0 (M + 1) 0 : ℤ) + (N 0 (M + 1) 1 : ℤ) + (N 0 (M + 1) 2 : ℤ) :=
    lvl (M + 1) 1 0 2 (by norm_num) (by norm_num)
  have f1_16 : (N 0 (M + 2) 0 : ℤ) = (N 0 (M + 1) (-1) : ℤ) + (N 0 (M + 1) 0 : ℤ) + (N 0 (M + 1) 1 : ℤ) :=
    lvl (M + 1) 0 (-1) 1 (by norm_num) (by norm_num)
  have f1_17 : (N 0 (M + 1) 7 : ℤ) = (N 0 M 6 : ℤ) + (N 0 M 7 : ℤ) + (N 0 M 8 : ℤ) :=
    lvl M 7 6 8 (by norm_num) (by norm_num)
  have f1_18 : (N 0 (M + 1) 6 : ℤ) = (N 0 M 5 : ℤ) + (N 0 M 6 : ℤ) + (N 0 M 7 : ℤ) :=
    lvl M 6 5 7 (by norm_num) (by norm_num)
  have f1_19 : (N 0 (M + 1) 5 : ℤ) = (N 0 M 4 : ℤ) + (N 0 M 5 : ℤ) + (N 0 M 6 : ℤ) :=
    lvl M 5 4 6 (by norm_num) (by norm_num)
  have f1_20 : (N 0 (M + 1) 4 : ℤ) = (N 0 M 3 : ℤ) + (N 0 M 4 : ℤ) + (N 0 M 5 : ℤ) :=
    lvl M 4 3 5 (by norm_num) (by norm_num)
  have f1_21 : (N 0 (M + 1) 3 : ℤ) = (N 0 M 2 : ℤ) + (N 0 M 3 : ℤ) + (N 0 M 4 : ℤ) :=
    lvl M 3 2 4 (by norm_num) (by norm_num)
  have f1_22 : (N 0 (M + 1) 2 : ℤ) = (N 0 M 1 : ℤ) + (N 0 M 2 : ℤ) + (N 0 M 3 : ℤ) :=
    lvl M 2 1 3 (by norm_num) (by norm_num)
  have f1_23 : (N 0 (M + 1) 1 : ℤ) = (N 0 M 0 : ℤ) + (N 0 M 1 : ℤ) + (N 0 M 2 : ℤ) :=
    lvl M 1 0 2 (by norm_num) (by norm_num)
  have f1_24 : (N 0 (M + 1) 0 : ℤ) = (N 0 M (-1) : ℤ) + (N 0 M 0 : ℤ) + (N 0 M 1 : ℤ) :=
    lvl M 0 (-1) 1 (by norm_num) (by norm_num)
  have f1_25 : (N 0 (M + 1) (-1) : ℤ) = (N 0 M (-2) : ℤ) + (N 0 M (-1) : ℤ) + (N 0 M 0 : ℤ) :=
    lvl M (-1) (-2) 0 (by norm_num) (by norm_num)
  have f1_26 : (N 0 M (-2) : ℤ) = (N 0 M 2 : ℤ) := sym M 2 (-2) (by norm_num)
  have f1_27 : (N 0 M (-1) : ℤ) = (N 0 M 1 : ℤ) := sym M 1 (-1) (by norm_num)
  have i1_1 := Irel M 1 0 2 (by norm_num) (by norm_num)
  have i1_2 := Irel M 2 1 3 (by norm_num) (by norm_num)
  have i1_3 := Irel M 3 2 4 (by norm_num) (by norm_num)
  have i1_4 := Irel M 4 3 5 (by norm_num) (by norm_num)
  have i1_5 := Irel M 5 4 6 (by norm_num) (by norm_num)
  have i1_6 := Irel M 6 5 7 (by norm_num) (by norm_num)
  have i1_7 := Irel M 7 6 8 (by norm_num) (by norm_num)
  have hD : (1 : ℤ) ≠ 0 := by positivity
  refine (mul_eq_zero.mp ?_).resolve_left hD
  push_cast
  linear_combination (-912 - 1018 * (M : ℤ) - 401 * (M : ℤ) ^ 2 - 68 * (M : ℤ) ^ 3 - 4 * (M : ℤ) ^ 4) * f1_0 +
      (2276 + 2289 * (M : ℤ) + 830 * (M : ℤ) ^ 2 + 132 * (M : ℤ) ^ 3 + 8 * (M : ℤ) ^ 4) * f1_1 +
      (-912 - 1018 * (M : ℤ) - 401 * (M : ℤ) ^ 2 - 68 * (M : ℤ) ^ 3 - 4 * (M : ℤ) ^ 4) * f1_2 +
      (-912 - 1018 * (M : ℤ) - 401 * (M : ℤ) ^ 2 - 68 * (M : ℤ) ^ 3 - 4 * (M : ℤ) ^ 4) * f1_3 +
      (3204 + 3165 * (M : ℤ) + 1167 * (M : ℤ) ^ 2 + 192 * (M : ℤ) ^ 3 + 12 * (M : ℤ) ^ 4) * f1_4 +
      (-912 - 1018 * (M : ℤ) - 401 * (M : ℤ) ^ 2 - 68 * (M : ℤ) ^ 3 - 4 * (M : ℤ) ^ 4) * f1_5 +
      (1364 + 1271 * (M : ℤ) + 429 * (M : ℤ) ^ 2 + 64 * (M : ℤ) ^ 3 + 4 * (M : ℤ) ^ 4) * f1_6 +
      (-1824 - 2036 * (M : ℤ) - 802 * (M : ℤ) ^ 2 - 136 * (M : ℤ) ^ 3 - 8 * (M : ℤ) ^ 4) * f1_7 +
      (1364 + 1271 * (M : ℤ) + 429 * (M : ℤ) ^ 2 + 64 * (M : ℤ) ^ 3 + 4 * (M : ℤ) ^ 4) * f1_8 +
      (-912 - 1018 * (M : ℤ) - 401 * (M : ℤ) ^ 2 - 68 * (M : ℤ) ^ 3 - 4 * (M : ℤ) ^ 4) * f1_9 +
      (-912 - 1018 * (M : ℤ) - 401 * (M : ℤ) ^ 2 - 68 * (M : ℤ) ^ 3 - 4 * (M : ℤ) ^ 4) * f1_10 +
      (452 + 253 * (M : ℤ) + 28 * (M : ℤ) ^ 2 - 4 * (M : ℤ) ^ 3) * f1_11 +
      (1832 + 1382 * (M : ℤ) + 393 * (M : ℤ) ^ 2 + 52 * (M : ℤ) ^ 3 + 4 * (M : ℤ) ^ 4) * f1_12 +
      (904 + 506 * (M : ℤ) + 56 * (M : ℤ) ^ 2 - 8 * (M : ℤ) ^ 3) * f1_13 +
      (1832 + 1382 * (M : ℤ) + 393 * (M : ℤ) ^ 2 + 52 * (M : ℤ) ^ 3 + 4 * (M : ℤ) ^ 4) * f1_14 +
      (452 + 253 * (M : ℤ) + 28 * (M : ℤ) ^ 2 - 4 * (M : ℤ) ^ 3) * f1_15 +
      (-912 - 1018 * (M : ℤ) - 401 * (M : ℤ) ^ 2 - 68 * (M : ℤ) ^ 3 - 4 * (M : ℤ) ^ 4) * f1_16 +
      (-912 - 1018 * (M : ℤ) - 401 * (M : ℤ) ^ 2 - 68 * (M : ℤ) ^ 3 - 4 * (M : ℤ) ^ 4) * f1_17 +
      (-460 - 765 * (M : ℤ) - 373 * (M : ℤ) ^ 2 - 72 * (M : ℤ) ^ 3 - 4 * (M : ℤ) ^ 4) * f1_18 +
      (1372 + 617 * (M : ℤ) + 20 * (M : ℤ) ^ 2 - 20 * (M : ℤ) ^ 3) * f1_19 +
      (3188 + 2141 * (M : ℤ) + 477 * (M : ℤ) ^ 2 + 40 * (M : ℤ) ^ 3 + 4 * (M : ℤ) ^ 4) * f1_20 +
      (4568 + 3270 * (M : ℤ) + 842 * (M : ℤ) ^ 2 + 96 * (M : ℤ) ^ 3 + 8 * (M : ℤ) ^ 4) * f1_21 +
      (3188 + 2141 * (M : ℤ) + 477 * (M : ℤ) ^ 2 + 40 * (M : ℤ) ^ 3 + 4 * (M : ℤ) ^ 4) * f1_22 +
      (1372 + 617 * (M : ℤ) + 20 * (M : ℤ) ^ 2 - 20 * (M : ℤ) ^ 3) * f1_23 +
      (-460 - 765 * (M : ℤ) - 373 * (M : ℤ) ^ 2 - 72 * (M : ℤ) ^ 3 - 4 * (M : ℤ) ^ 4) * f1_24 +
      (-912 - 1018 * (M : ℤ) - 401 * (M : ℤ) ^ 2 - 68 * (M : ℤ) ^ 3 - 4 * (M : ℤ) ^ 4) * f1_25 +
      (-912 - 1018 * (M : ℤ) - 401 * (M : ℤ) ^ 2 - 68 * (M : ℤ) ^ 3 - 4 * (M : ℤ) ^ 4) * f1_26 +
      (-1372 - 1783 * (M : ℤ) - 774 * (M : ℤ) ^ 2 - 140 * (M : ℤ) ^ 3 - 8 * (M : ℤ) ^ 4) * f1_27 +
      (1166 + 754 * (M : ℤ) + 160 * (M : ℤ) ^ 2 + 8 * (M : ℤ) ^ 3) * i1_1 +
      (1562 + 1018 * (M : ℤ) + 208 * (M : ℤ) ^ 2 + 8 * (M : ℤ) ^ 3) * i1_2 +
      (1380 + 840 * (M : ℤ) + 144 * (M : ℤ) ^ 2) * i1_3 +
      (706 + 374 * (M : ℤ) + 32 * (M : ℤ) ^ 2 - 8 * (M : ℤ) ^ 3) * i1_4 +
      (196 - 3 * (M : ℤ) - 52 * (M : ℤ) ^ 2 - 12 * (M : ℤ) ^ 3) * i1_5 +
      (-82 - 130 * (M : ℤ) - 56 * (M : ℤ) ^ 2 - 8 * (M : ℤ) ^ 3) * i1_6 +
      (-114 - 113 * (M : ℤ) - 36 * (M : ℤ) ^ 2 - 4 * (M : ℤ) ^ 3) * i1_7

end OMA.P025181

theorem OMA.solution : type_of% @OMA.S_oeis_a025181.main :=
  ⟨OMA.P025181.rec0, OMA.P025181.rec1⟩
