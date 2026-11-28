import OMAStatements.S_oeis_a026013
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

/-! ### Nonnegative walks -/

/-- Walks staying nonnegative. -/
def WkP (k : ℕ) (x y : ℤ) (n : ℕ) : Set (Fin (n + 1) → ℤ) := {s | s ∈ Wk k x y n ∧ ∀ i, 0 ≤ s i}

/-- Number of nonnegative walks from x to y. -/
def P : ℕ → ℕ → ℤ → ℤ → ℕ
  | _, 0, x, y => if x = y ∧ 0 ≤ x then 1 else 0
  | 0, n + 1, x, y => if 0 ≤ x then P 0 n (x - 1) y + P 0 n x y + P 0 n (x + 1) y else 0
  | k + 1, n + 1, x, y => if 0 ≤ x then P k n (x - 1) y + P k n (x + 1) y else 0

lemma P_zero (k : ℕ) (x y : ℤ) : P k 0 x y = if x = y ∧ 0 ≤ x then 1 else 0 := by
  cases k <;> rfl

lemma P_zero_succ (n : ℕ) (x y : ℤ) :
    P 0 (n + 1) x y = if 0 ≤ x then P 0 n (x - 1) y + P 0 n x y + P 0 n (x + 1) y else 0 := rfl

lemma P_succ_succ (k n : ℕ) (x y : ℤ) :
    P (k + 1) (n + 1) x y = if 0 ≤ x then P k n (x - 1) y + P k n (x + 1) y else 0 := rfl

lemma memP_succ (k : ℕ) (x y : ℤ) (n : ℕ) (s : Fin (n + 2) → ℤ) :
    s ∈ WkP k x y (n + 1) ↔ s ∈ Wk k x y (n + 1) ∧ 0 ≤ x ∧ Fin.tail s ∈ WkP (k - 1) (s 1) y n := by
  constructor
  · rintro ⟨hs, hp⟩
    obtain ⟨h0, _, ht⟩ := (mem_succ k x y n s).mp hs
    exact ⟨hs, by rw [← h0]; exact hp 0, ht, fun i => hp i.succ⟩
  · rintro ⟨hs, hx, _, hp⟩
    obtain ⟨h0, _, _⟩ := (mem_succ k x y n s).mp hs
    refine ⟨hs, fun i => ?_⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · rw [h0]
      exact hx
    · exact hp i'

lemma imageP_cons (k : ℕ) (x y δ : ℤ) (n : ℕ) (hδ : stepOK k δ) (hx : 0 ≤ x) (s : Fin (n + 2) → ℤ) :
    s ∈ (cons x n) '' (WkP (k - 1) (x + δ) y n) ↔ s ∈ WkP k x y (n + 1) ∧ s 1 = x + δ := by
  constructor
  · rintro ⟨t, ⟨ht, hp⟩, rfl⟩
    have h := (image_cons k x y δ n hδ (cons x n t)).mp ⟨t, ht, rfl⟩
    refine ⟨(memP_succ k x y n _).mpr ⟨h.1, hx, ?_⟩, h.2⟩
    rw [h.2, tail_cons]
    exact ⟨ht, hp⟩
  · rintro ⟨hs, h1⟩
    obtain ⟨hs', _, ht⟩ := (memP_succ k x y n s).mp hs
    obtain ⟨h0, _, _⟩ := (mem_succ k x y n s).mp hs'
    refine ⟨Fin.tail s, ?_, ?_⟩
    · rw [h1] at ht
      exact ht
    · rw [← h0]
      exact cons_self_tail n s

/-- Finiteness and cardinality of the sets of nonnegative walks. -/
theorem cntP (n : ℕ) : ∀ (k : ℕ) (x y : ℤ), (WkP k x y n).Finite ∧ (WkP k x y n).ncard = P k n x y := by
  induction n with
  | zero =>
    intro k x y
    by_cases hxy : x = y ∧ 0 ≤ x
    · obtain ⟨rfl, hx⟩ := hxy
      have h : WkP k x x 0 = {fun _ => x} := by
        ext s
        simp only [Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨h0, _⟩, _⟩
          funext i
          exact h0 i (by omega)
        · rintro rfl
          refine ⟨⟨fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩, fun _ => hx⟩ <;> intro i j hij <;> omega
      rw [h, P_zero, if_pos ⟨rfl, hx⟩]
      simp
    · have h : WkP k x y 0 = ∅ := by
        ext s
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨h0, hl, _⟩, hp⟩
        apply hxy
        refine ⟨(h0 0 rfl).symm.trans (hl 0 rfl), ?_⟩
        rw [← h0 0 rfl]
        exact hp 0
      rw [h, P_zero, if_neg hxy]
      simp
  | succ n ih =>
    intro k x y
    by_cases hx : 0 ≤ x
    swap
    · have h : WkP k x y (n + 1) = ∅ := by
        ext s
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hs
        exact hx ((memP_succ k x y n s).mp hs).2.1
      rw [h]
      rcases k with _ | k
      · rw [P_zero_succ, if_neg hx]
        simp
      · rw [P_succ_succ, if_neg hx]
        simp
    have hdisj : ∀ δ₁ δ₂ : ℤ, δ₁ ≠ δ₂ → ∀ (A B : Set (Fin (n + 1) → ℤ)),
        (∀ t ∈ A, t 0 = x + δ₁) → (∀ t ∈ B, t 0 = x + δ₂) →
        Disjoint ((cons x n) '' A) ((cons x n) '' B) := by
      intro δ₁ δ₂ hne A B hA hB
      rw [Set.disjoint_left]
      rintro s ⟨t, ht, rfl⟩ ⟨t', ht', h⟩
      have := cons_inj x n h
      subst this
      have h1 := hA _ ht
      have h2 := hB _ ht'
      omega
    have hW0 : ∀ (k' : ℕ) (δ : ℤ), ∀ t ∈ WkP k' (x + δ) y n, t 0 = x + δ := fun k' δ t ht => ht.1.1 0 rfl
    rcases k with _ | k
    · have hset : WkP 0 x y (n + 1) = (cons x n '' WkP 0 (x + (-1)) y n ∪ cons x n '' WkP 0 (x + 0) y n)
          ∪ cons x n '' WkP 0 (x + 1) y n := by
        ext s
        simp only [Set.mem_union]
        rw [imageP_cons 0 x y (-1) n (by simp [stepOK]) hx, imageP_cons 0 x y 0 n (by simp [stepOK]) hx,
          imageP_cons 0 x y 1 n (by simp [stepOK]) hx]
        constructor
        · intro hs
          obtain ⟨h0, hst, _⟩ := (mem_succ 0 x y n s).mp hs.1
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
        c1, c2, c3, P_zero_succ, if_pos hx]
      rw [show x + -1 = x - 1 from by ring, show x + 0 = x from by ring]
    · have hset : WkP (k + 1) x y (n + 1) = cons x n '' WkP k (x + (-1)) y n ∪ cons x n '' WkP k (x + 1) y n := by
        ext s
        simp only [Set.mem_union]
        have e1 := imageP_cons (k + 1) x y (-1) n (by simp [stepOK]) hx s
        have e2 := imageP_cons (k + 1) x y 1 n (by simp [stepOK]) hx s
        rw [Nat.add_sub_cancel] at e1 e2
        rw [e1, e2]
        constructor
        · intro hs
          obtain ⟨h0, hst, _⟩ := (mem_succ (k + 1) x y n s).mp hs.1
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
        Set.ncard_image_of_injective _ (cons_inj x n), c1, c3, P_succ_succ, if_pos hx]
      rw [show x + -1 = x - 1 from by ring]

/-- The reflection principle. -/
theorem reflect (n : ℕ) : ∀ x y : ℤ, -1 ≤ x → 0 ≤ y →
    (P 0 n x y : ℤ) = (N 0 n (y - x) : ℤ) - (N 0 n (y + x + 2) : ℤ) := by
  induction n with
  | zero =>
    intro x y hx hy
    rw [P_zero, N_zero, N_zero, if_neg (by omega : ¬ (y + x + 2 = 0))]
    by_cases h : x = y ∧ 0 ≤ x
    · rw [if_pos h, if_pos (by omega)]
      norm_num
    · rw [if_neg h, if_neg (by omega)]
      norm_num
  | succ n ih =>
    intro x y hx hy
    rw [P_zero_succ, N_zero_succ, N_zero_succ]
    by_cases h : 0 ≤ x
    · rw [if_pos h]
      have h1 := ih (x - 1) y (by omega) hy
      have h2 := ih x y hx hy
      have h3 := ih (x + 1) y (by omega) hy
      rw [show y - (x - 1) = y - x + 1 from by ring, show y + (x - 1) + 2 = y + x + 2 - 1 from by ring] at h1
      rw [show y - (x + 1) = y - x - 1 from by ring, show y + (x + 1) + 2 = y + x + 2 + 1 from by ring] at h3
      push_cast
      linear_combination h1 + h2 + h3
    · have hx1 : x = -1 := by omega
      subst hx1
      rw [if_neg h, show y - -1 - 1 = y + -1 + 2 - 1 from by ring, show y - -1 = y + -1 + 2 from by ring]
      push_cast
      ring

/-- Natural-number valued walks (the values are automatically nonnegative). -/
def WkN (k x y : ℕ) (n : ℕ) : Set (Fin (n + 1) → ℕ) :=
  {s | (∀ i : Fin (n + 1), i.val = 0 → s i = x) ∧
       (∀ i : Fin (n + 1), i.val = n → s i = y) ∧
       (∀ i j : Fin (n + 1), j.val = i.val + 1 → j.val ≤ k → |(s j : ℤ) - (s i : ℤ)| = 1) ∧
       (∀ i j : Fin (n + 1), j.val = i.val + 1 → k < j.val → |(s j : ℤ) - (s i : ℤ)| ≤ 1)}

lemma ncard_WkN (k x y n : ℕ) : (WkN k x y n).ncard = P k n (x : ℤ) (y : ℤ) := by
  have hinj : Function.Injective (fun (s : Fin (n + 1) → ℕ) (i : Fin (n + 1)) => ((s i : ℕ) : ℤ)) := by
    intro s s' h
    funext i
    have := congrFun h i
    dsimp only at this
    exact_mod_cast this
  have himg : (fun (s : Fin (n + 1) → ℕ) (i : Fin (n + 1)) => ((s i : ℕ) : ℤ)) '' WkN k x y n
      = WkP k (x : ℤ) (y : ℤ) n := by
    ext z
    constructor
    · rintro ⟨s, ⟨h0, hl, h1, h2⟩, rfl⟩
      refine ⟨⟨fun i hi => ?_, fun i hi => ?_, fun i j hij hjk => h1 i j hij hjk,
        fun i j hij hjk => h2 i j hij hjk⟩, fun i => Int.natCast_nonneg _⟩
      · show ((s i : ℕ) : ℤ) = (x : ℤ)
        exact_mod_cast h0 i hi
      · show ((s i : ℕ) : ℤ) = (y : ℤ)
        exact_mod_cast hl i hi
    · rintro ⟨⟨h0, hl, h1, h2⟩, hp⟩
      have hz : ∀ i, ((z i).toNat : ℤ) = z i := fun i => Int.toNat_of_nonneg (hp i)
      refine ⟨fun i => (z i).toNat, ⟨fun i hi => ?_, fun i hi => ?_, fun i j hij hjk => ?_,
        fun i j hij hjk => ?_⟩, ?_⟩
      · show (z i).toNat = x
        have := h0 i hi
        have h' := hz i
        omega
      · show (z i).toNat = y
        have := hl i hi
        have h' := hz i
        omega
      · show |((z j).toNat : ℤ) - ((z i).toNat : ℤ)| = 1
        rw [hz, hz]
        exact h1 i j hij hjk
      · show |((z j).toNat : ℤ) - ((z i).toNat : ℤ)| ≤ 1
        rw [hz, hz]
        exact h2 i j hij hjk
      · funext i
        exact hz i
  rw [← (cntP n k x y).2, ← himg]
  exact (Set.ncard_image_of_injective _ hinj).symm

/-- The reflection principle for any number of forced ±1 steps. -/
theorem reflectK (n : ℕ) : ∀ (k : ℕ) (x y : ℤ), -1 ≤ x → 0 ≤ y →
    (P k n x y : ℤ) = (N k n (y - x) : ℤ) - (N k n (y + x + 2) : ℤ) := by
  induction n with
  | zero =>
    intro k x y hx hy
    rw [P_zero, N_zero, N_zero, if_neg (by omega : ¬ (y + x + 2 = 0))]
    by_cases h : x = y ∧ 0 ≤ x
    · rw [if_pos h, if_pos (by omega)]
      norm_num
    · rw [if_neg h, if_neg (by omega)]
      norm_num
  | succ n ih =>
    intro k x y hx hy
    rcases k with _ | k
    · exact reflect (n + 1) x y hx hy
    · rw [P_succ_succ, N_succ_succ, N_succ_succ]
      by_cases h : 0 ≤ x
      · rw [if_pos h]
        have h1 := ih k (x - 1) y (by omega) hy
        have h3 := ih k (x + 1) y (by omega) hy
        rw [show y - (x - 1) = y - x + 1 from by ring, show y + (x - 1) + 2 = y + x + 2 - 1 from by ring] at h1
        rw [show y - (x + 1) = y - x - 1 from by ring, show y + (x + 1) + 2 = y + x + 2 + 1 from by ring] at h3
        push_cast
        linear_combination h1 + h3
      · have hx1 : x = -1 := by omega
        subst hx1
        rw [if_neg h, show y - -1 - 1 = y + -1 + 2 - 1 from by ring, show y - -1 + 1 = y + -1 + 2 + 1 from by ring]
        push_cast
        ring

lemma NB_symm (n : ℕ) : ∀ d : ℤ, N n n (-d) = N n n d := by
  induction n with
  | zero =>
    intro d
    rw [N_zero, N_zero]
    by_cases h : d = 0
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  | succ n ih =>
    intro d
    rw [N_succ_succ, N_succ_succ, show -d - 1 = -(d + 1) from by ring, show -d + 1 = -(d - 1) from by ring,
      ih, ih]
    ring

/-- The relation between neighbouring binomial path counts. -/
lemma IrelB0 (n : ℕ) : ∀ d : ℤ, ((n : ℤ) + d + 2) * (N n n (d + 2) : ℤ) - ((n : ℤ) - d) * (N n n d : ℤ) = 0 := by
  induction n with
  | zero =>
    intro d
    rw [N_zero, N_zero]
    by_cases h1 : d = -2
    · subst h1
      norm_num
    · by_cases h2 : d = 0
      · subst h2
        norm_num
      · rw [if_neg (by omega), if_neg h2]
        norm_num
  | succ n ih =>
    intro d
    rw [N_succ_succ, N_succ_succ]
    have h1 := ih (d + 1)
    have h2 := ih (d - 1)
    rw [show d + 1 + 2 = d + 2 + 1 from by ring] at h1
    rw [show d - 1 + 2 = d + 1 from by ring] at h2
    rw [show d + 2 - 1 = d + 1 from by ring]
    push_cast
    linear_combination h1 + h2

lemma IrelB (n : ℕ) (d dp : ℤ) (h : d + 2 = dp) :
    ((n : ℤ) + d + 2) * (N n n dp : ℤ) - ((n : ℤ) - d) * (N n n d : ℤ) = 0 := by
  subst h
  exact IrelB0 n d

lemma symB (n : ℕ) (d dn : ℤ) (h : -d = dn) : (N n n dn : ℤ) = N n n d := by
  subst h
  rw [NB_symm]


end OMA.Walk

namespace OMA.P026013

open OMA.Walk

lemma walks_eq (n : ℕ) : OMA.S_oeis_a026013.walks n = WkN (2 * n) 2 4 (2 * n) := by
  ext s
  constructor
  · rintro ⟨h0, hl, h1⟩
    exact ⟨h0, hl, fun i j hij _ => h1 i j hij, fun i j hij hjk => by have := j.isLt; omega⟩
  · rintro ⟨h0, hl, h1, _⟩
    exact ⟨h0, hl, fun i j hij => h1 i j hij (by have := j.isLt; omega)⟩

lemma a_eq (n : ℕ) : OMA.S_oeis_a026013.a n = (N (2 * n) (2 * n) 2 : ℤ) - (N (2 * n) (2 * n) 8 : ℤ) := by
  unfold OMA.S_oeis_a026013.a
  rw [walks_eq, ncard_WkN]
  have h : (P (2 * n) (2 * n) 2 4 : ℤ) = (N (2 * n) (2 * n) 2 : ℤ) - (N (2 * n) (2 * n) 8 : ℤ) := by
    have h' := reflectK (2 * n) (2 * n) 2 4 (by norm_num) (by norm_num)
    rw [h']
    norm_num
  have e1 : (((2 : ℕ) : ℤ)) = 2 := by norm_num
  have e2 : (((4 : ℕ) : ℤ)) = 4 := by norm_num
  rw [e1, e2]
  exact h

theorem rec0 : ∀ n : ℕ, 3 ≤ n → ((n : ℤ) + 4) * ((n : ℤ) + 1) * OMA.S_oeis_a026013.a n - 4 * ((n : ℤ) ^ 2 + 4 * (n : ℤ) + 6) * OMA.S_oeis_a026013.a (n - 1) + 4 * (2 * (n : ℤ) - 3) * OMA.S_oeis_a026013.a (n - 2)= 0 := by
  intro n hn
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 3 := ⟨n - 3, by omega⟩
  have e0 : OMA.S_oeis_a026013.a (M + 3) = (N (2 * M + 6) (2 * M + 6) 2 : ℤ) - (N (2 * M + 6) (2 * M + 6) 8 : ℤ) := by
    rw [show M + 3 = M + 3 from by omega, a_eq, show 2 * (M + 3) = 2 * M + 6 from by ring]
  have e1 : OMA.S_oeis_a026013.a (M + 3 - 1) = (N (2 * M + 4) (2 * M + 4) 2 : ℤ) - (N (2 * M + 4) (2 * M + 4) 8 : ℤ) := by
    rw [show M + 3 - 1 = M + 2 from by omega, a_eq, show 2 * (M + 2) = 2 * M + 4 from by ring]
  have e2 : OMA.S_oeis_a026013.a (M + 3 - 2) = (N (2 * M + 2) (2 * M + 2) 2 : ℤ) - (N (2 * M + 2) (2 * M + 2) 8 : ℤ) := by
    rw [show M + 3 - 2 = M + 1 from by omega, a_eq, show 2 * (M + 1) = 2 * M + 2 from by ring]
  rw [e0, e1, e2]
  have f0 : (N (2 * M + 6) (2 * M + 6) 8 : ℤ) = (N (2 * M + 5) (2 * M + 5) 7 : ℤ) + (N (2 * M + 5) (2 * M + 5) 9 : ℤ) :=
    lvlk (2 * M + 5) (2 * M + 5) 8 7 9 (by norm_num) (by norm_num)
  have f1 : (N (2 * M + 6) (2 * M + 6) 2 : ℤ) = (N (2 * M + 5) (2 * M + 5) 1 : ℤ) + (N (2 * M + 5) (2 * M + 5) 3 : ℤ) :=
    lvlk (2 * M + 5) (2 * M + 5) 2 1 3 (by norm_num) (by norm_num)
  have f2 : (N (2 * M + 5) (2 * M + 5) 9 : ℤ) = (N (2 * M + 4) (2 * M + 4) 8 : ℤ) + (N (2 * M + 4) (2 * M + 4) 10 : ℤ) :=
    lvlk (2 * M + 4) (2 * M + 4) 9 8 10 (by norm_num) (by norm_num)
  have f3 : (N (2 * M + 5) (2 * M + 5) 7 : ℤ) = (N (2 * M + 4) (2 * M + 4) 6 : ℤ) + (N (2 * M + 4) (2 * M + 4) 8 : ℤ) :=
    lvlk (2 * M + 4) (2 * M + 4) 7 6 8 (by norm_num) (by norm_num)
  have f4 : (N (2 * M + 5) (2 * M + 5) 3 : ℤ) = (N (2 * M + 4) (2 * M + 4) 2 : ℤ) + (N (2 * M + 4) (2 * M + 4) 4 : ℤ) :=
    lvlk (2 * M + 4) (2 * M + 4) 3 2 4 (by norm_num) (by norm_num)
  have f5 : (N (2 * M + 5) (2 * M + 5) 1 : ℤ) = (N (2 * M + 4) (2 * M + 4) 0 : ℤ) + (N (2 * M + 4) (2 * M + 4) 2 : ℤ) :=
    lvlk (2 * M + 4) (2 * M + 4) 1 0 2 (by norm_num) (by norm_num)
  have f6 : (N (2 * M + 4) (2 * M + 4) 10 : ℤ) = (N (2 * M + 3) (2 * M + 3) 9 : ℤ) + (N (2 * M + 3) (2 * M + 3) 11 : ℤ) :=
    lvlk (2 * M + 3) (2 * M + 3) 10 9 11 (by norm_num) (by norm_num)
  have f7 : (N (2 * M + 4) (2 * M + 4) 8 : ℤ) = (N (2 * M + 3) (2 * M + 3) 7 : ℤ) + (N (2 * M + 3) (2 * M + 3) 9 : ℤ) :=
    lvlk (2 * M + 3) (2 * M + 3) 8 7 9 (by norm_num) (by norm_num)
  have f8 : (N (2 * M + 4) (2 * M + 4) 6 : ℤ) = (N (2 * M + 3) (2 * M + 3) 5 : ℤ) + (N (2 * M + 3) (2 * M + 3) 7 : ℤ) :=
    lvlk (2 * M + 3) (2 * M + 3) 6 5 7 (by norm_num) (by norm_num)
  have f9 : (N (2 * M + 4) (2 * M + 4) 4 : ℤ) = (N (2 * M + 3) (2 * M + 3) 3 : ℤ) + (N (2 * M + 3) (2 * M + 3) 5 : ℤ) :=
    lvlk (2 * M + 3) (2 * M + 3) 4 3 5 (by norm_num) (by norm_num)
  have f10 : (N (2 * M + 4) (2 * M + 4) 2 : ℤ) = (N (2 * M + 3) (2 * M + 3) 1 : ℤ) + (N (2 * M + 3) (2 * M + 3) 3 : ℤ) :=
    lvlk (2 * M + 3) (2 * M + 3) 2 1 3 (by norm_num) (by norm_num)
  have f11 : (N (2 * M + 4) (2 * M + 4) 0 : ℤ) = (N (2 * M + 3) (2 * M + 3) (-1) : ℤ) + (N (2 * M + 3) (2 * M + 3) 1 : ℤ) :=
    lvlk (2 * M + 3) (2 * M + 3) 0 (-1) 1 (by norm_num) (by norm_num)
  have f12 : (N (2 * M + 3) (2 * M + 3) 11 : ℤ) = (N (2 * M + 2) (2 * M + 2) 10 : ℤ) + (N (2 * M + 2) (2 * M + 2) 12 : ℤ) :=
    lvlk (2 * M + 2) (2 * M + 2) 11 10 12 (by norm_num) (by norm_num)
  have f13 : (N (2 * M + 3) (2 * M + 3) 9 : ℤ) = (N (2 * M + 2) (2 * M + 2) 8 : ℤ) + (N (2 * M + 2) (2 * M + 2) 10 : ℤ) :=
    lvlk (2 * M + 2) (2 * M + 2) 9 8 10 (by norm_num) (by norm_num)
  have f14 : (N (2 * M + 3) (2 * M + 3) 7 : ℤ) = (N (2 * M + 2) (2 * M + 2) 6 : ℤ) + (N (2 * M + 2) (2 * M + 2) 8 : ℤ) :=
    lvlk (2 * M + 2) (2 * M + 2) 7 6 8 (by norm_num) (by norm_num)
  have f15 : (N (2 * M + 3) (2 * M + 3) 3 : ℤ) = (N (2 * M + 2) (2 * M + 2) 2 : ℤ) + (N (2 * M + 2) (2 * M + 2) 4 : ℤ) :=
    lvlk (2 * M + 2) (2 * M + 2) 3 2 4 (by norm_num) (by norm_num)
  have f16 : (N (2 * M + 3) (2 * M + 3) 1 : ℤ) = (N (2 * M + 2) (2 * M + 2) 0 : ℤ) + (N (2 * M + 2) (2 * M + 2) 2 : ℤ) :=
    lvlk (2 * M + 2) (2 * M + 2) 1 0 2 (by norm_num) (by norm_num)
  have f17 : (N (2 * M + 3) (2 * M + 3) (-1) : ℤ) = (N (2 * M + 2) (2 * M + 2) (-2) : ℤ) + (N (2 * M + 2) (2 * M + 2) 0 : ℤ) :=
    lvlk (2 * M + 2) (2 * M + 2) (-1) (-2) 0 (by norm_num) (by norm_num)
  have f18 : (N (2 * M + 2) (2 * M + 2) 12 : ℤ) = (N (2 * M + 1) (2 * M + 1) 11 : ℤ) + (N (2 * M + 1) (2 * M + 1) 13 : ℤ) :=
    lvlk (2 * M + 1) (2 * M + 1) 12 11 13 (by norm_num) (by norm_num)
  have f19 : (N (2 * M + 2) (2 * M + 2) 10 : ℤ) = (N (2 * M + 1) (2 * M + 1) 9 : ℤ) + (N (2 * M + 1) (2 * M + 1) 11 : ℤ) :=
    lvlk (2 * M + 1) (2 * M + 1) 10 9 11 (by norm_num) (by norm_num)
  have f20 : (N (2 * M + 2) (2 * M + 2) 8 : ℤ) = (N (2 * M + 1) (2 * M + 1) 7 : ℤ) + (N (2 * M + 1) (2 * M + 1) 9 : ℤ) :=
    lvlk (2 * M + 1) (2 * M + 1) 8 7 9 (by norm_num) (by norm_num)
  have f21 : (N (2 * M + 2) (2 * M + 2) 6 : ℤ) = (N (2 * M + 1) (2 * M + 1) 5 : ℤ) + (N (2 * M + 1) (2 * M + 1) 7 : ℤ) :=
    lvlk (2 * M + 1) (2 * M + 1) 6 5 7 (by norm_num) (by norm_num)
  have f22 : (N (2 * M + 2) (2 * M + 2) 4 : ℤ) = (N (2 * M + 1) (2 * M + 1) 3 : ℤ) + (N (2 * M + 1) (2 * M + 1) 5 : ℤ) :=
    lvlk (2 * M + 1) (2 * M + 1) 4 3 5 (by norm_num) (by norm_num)
  have f23 : (N (2 * M + 2) (2 * M + 2) 2 : ℤ) = (N (2 * M + 1) (2 * M + 1) 1 : ℤ) + (N (2 * M + 1) (2 * M + 1) 3 : ℤ) :=
    lvlk (2 * M + 1) (2 * M + 1) 2 1 3 (by norm_num) (by norm_num)
  have f24 : (N (2 * M + 2) (2 * M + 2) 0 : ℤ) = (N (2 * M + 1) (2 * M + 1) (-1) : ℤ) + (N (2 * M + 1) (2 * M + 1) 1 : ℤ) :=
    lvlk (2 * M + 1) (2 * M + 1) 0 (-1) 1 (by norm_num) (by norm_num)
  have f25 : (N (2 * M + 2) (2 * M + 2) (-2) : ℤ) = (N (2 * M + 1) (2 * M + 1) (-3) : ℤ) + (N (2 * M + 1) (2 * M + 1) (-1) : ℤ) :=
    lvlk (2 * M + 1) (2 * M + 1) (-2) (-3) (-1) (by norm_num) (by norm_num)
  have f26 : (N (2 * M + 1) (2 * M + 1) 13 : ℤ) = (N (2 * M) (2 * M) 12 : ℤ) + (N (2 * M) (2 * M) 14 : ℤ) :=
    lvlk (2 * M) (2 * M) 13 12 14 (by norm_num) (by norm_num)
  have f27 : (N (2 * M + 1) (2 * M + 1) 11 : ℤ) = (N (2 * M) (2 * M) 10 : ℤ) + (N (2 * M) (2 * M) 12 : ℤ) :=
    lvlk (2 * M) (2 * M) 11 10 12 (by norm_num) (by norm_num)
  have f28 : (N (2 * M + 1) (2 * M + 1) 9 : ℤ) = (N (2 * M) (2 * M) 8 : ℤ) + (N (2 * M) (2 * M) 10 : ℤ) :=
    lvlk (2 * M) (2 * M) 9 8 10 (by norm_num) (by norm_num)
  have f29 : (N (2 * M + 1) (2 * M + 1) 7 : ℤ) = (N (2 * M) (2 * M) 6 : ℤ) + (N (2 * M) (2 * M) 8 : ℤ) :=
    lvlk (2 * M) (2 * M) 7 6 8 (by norm_num) (by norm_num)
  have f30 : (N (2 * M + 1) (2 * M + 1) 3 : ℤ) = (N (2 * M) (2 * M) 2 : ℤ) + (N (2 * M) (2 * M) 4 : ℤ) :=
    lvlk (2 * M) (2 * M) 3 2 4 (by norm_num) (by norm_num)
  have f31 : (N (2 * M + 1) (2 * M + 1) 1 : ℤ) = (N (2 * M) (2 * M) 0 : ℤ) + (N (2 * M) (2 * M) 2 : ℤ) :=
    lvlk (2 * M) (2 * M) 1 0 2 (by norm_num) (by norm_num)
  have f32 : (N (2 * M + 1) (2 * M + 1) (-1) : ℤ) = (N (2 * M) (2 * M) (-2) : ℤ) + (N (2 * M) (2 * M) 0 : ℤ) :=
    lvlk (2 * M) (2 * M) (-1) (-2) 0 (by norm_num) (by norm_num)
  have f33 : (N (2 * M + 1) (2 * M + 1) (-3) : ℤ) = (N (2 * M) (2 * M) (-4) : ℤ) + (N (2 * M) (2 * M) (-2) : ℤ) :=
    lvlk (2 * M) (2 * M) (-3) (-4) (-2) (by norm_num) (by norm_num)
  have f34 : (N (2 * M) (2 * M) (-4) : ℤ) = (N (2 * M) (2 * M) 4 : ℤ) := symB (2 * M) 4 (-4) (by norm_num)
  have f35 : (N (2 * M) (2 * M) (-2) : ℤ) = (N (2 * M) (2 * M) 2 : ℤ) := symB (2 * M) 2 (-2) (by norm_num)
  have i0 := IrelB (2 * M) 0 2 (by norm_num)
  push_cast at i0
  have i2 := IrelB (2 * M) 2 4 (by norm_num)
  push_cast at i2
  have i4 := IrelB (2 * M) 4 6 (by norm_num)
  push_cast at i4
  have i6 := IrelB (2 * M) 6 8 (by norm_num)
  push_cast at i6
  have i8 := IrelB (2 * M) 8 10 (by norm_num)
  push_cast at i8
  have i10 := IrelB (2 * M) 10 12 (by norm_num)
  push_cast at i10
  have i12 := IrelB (2 * M) 12 14 (by norm_num)
  push_cast at i12
  have hD : (2 * 1 : ℤ) ≠ 0 := by positivity
  refine (mul_eq_zero.mp ?_).resolve_left hD
  push_cast
  linear_combination (-56 - 22 * (M : ℤ) - 2 * (M : ℤ) ^ 2) * f0 +
      (56 + 22 * (M : ℤ) + 2 * (M : ℤ) ^ 2) * f1 +
      (-56 - 22 * (M : ℤ) - 2 * (M : ℤ) ^ 2) * f2 +
      (-56 - 22 * (M : ℤ) - 2 * (M : ℤ) ^ 2) * f3 +
      (56 + 22 * (M : ℤ) + 2 * (M : ℤ) ^ 2) * f4 +
      (56 + 22 * (M : ℤ) + 2 * (M : ℤ) ^ 2) * f5 +
      (-56 - 22 * (M : ℤ) - 2 * (M : ℤ) ^ 2) * f6 +
      (104 + 36 * (M : ℤ) + 4 * (M : ℤ) ^ 2) * f7 +
      (-56 - 22 * (M : ℤ) - 2 * (M : ℤ) ^ 2) * f8 +
      (56 + 22 * (M : ℤ) + 2 * (M : ℤ) ^ 2) * f9 +
      (-104 - 36 * (M : ℤ) - 4 * (M : ℤ) ^ 2) * f10 +
      (56 + 22 * (M : ℤ) + 2 * (M : ℤ) ^ 2) * f11 +
      (-56 - 22 * (M : ℤ) - 2 * (M : ℤ) ^ 2) * f12 +
      (48 + 14 * (M : ℤ) + 2 * (M : ℤ) ^ 2) * f13 +
      (48 + 14 * (M : ℤ) + 2 * (M : ℤ) ^ 2) * f14 +
      (-48 - 14 * (M : ℤ) - 2 * (M : ℤ) ^ 2) * f15 +
      (-48 - 14 * (M : ℤ) - 2 * (M : ℤ) ^ 2) * f16 +
      (56 + 22 * (M : ℤ) + 2 * (M : ℤ) ^ 2) * f17 +
      (-56 - 22 * (M : ℤ) - 2 * (M : ℤ) ^ 2) * f18 +
      (-8 - 8 * (M : ℤ)) * f19 +
      (72 + 12 * (M : ℤ) + 4 * (M : ℤ) ^ 2) * f20 +
      (48 + 14 * (M : ℤ) + 2 * (M : ℤ) ^ 2) * f21 +
      (-48 - 14 * (M : ℤ) - 2 * (M : ℤ) ^ 2) * f22 +
      (-72 - 12 * (M : ℤ) - 4 * (M : ℤ) ^ 2) * f23 +
      (8 + 8 * (M : ℤ)) * f24 +
      (56 + 22 * (M : ℤ) + 2 * (M : ℤ) ^ 2) * f25 +
      (-56 - 22 * (M : ℤ) - 2 * (M : ℤ) ^ 2) * f26 +
      (-64 - 30 * (M : ℤ) - 2 * (M : ℤ) ^ 2) * f27 +
      (64 + 4 * (M : ℤ) + 4 * (M : ℤ) ^ 2) * f28 +
      (120 + 26 * (M : ℤ) + 6 * (M : ℤ) ^ 2) * f29 +
      (-120 - 26 * (M : ℤ) - 6 * (M : ℤ) ^ 2) * f30 +
      (-64 - 4 * (M : ℤ) - 4 * (M : ℤ) ^ 2) * f31 +
      (64 + 30 * (M : ℤ) + 2 * (M : ℤ) ^ 2) * f32 +
      (56 + 22 * (M : ℤ) + 2 * (M : ℤ) ^ 2) * f33 +
      (56 + 22 * (M : ℤ) + 2 * (M : ℤ) ^ 2) * f34 +
      (120 + 52 * (M : ℤ) + 4 * (M : ℤ) ^ 2) * f35 +
      (-13 + (M : ℤ)) * i0 +
      (-19 + 4 * (M : ℤ)) * i2 +
      (3 + 6 * (M : ℤ)) * i4 +
      (17 + 3 * (M : ℤ)) * i6 +
      (6 - 2 * (M : ℤ)) * i8 +
      (-6 - 3 * (M : ℤ)) * i10 +
      (-4 - (M : ℤ)) * i12

end OMA.P026013

theorem OMA.solution : type_of% @OMA.S_oeis_a026013.main := OMA.P026013.rec0
