import OMAStatements.S_oeis_a372015
import Mathlib

open OMA.S_oeis_a372015 PowerSeries

namespace OMA.P

/-! ### colored compositions: coloredCount (n + 1) = fib (2 n + 2) -/

lemma sum_completions : ∀ r k : ℕ,
    ((completions r k).map List.prod).sum = k * Nat.fib (2 * r + 1) + Nat.fib (2 * r) := by
  intro r
  induction r with
  | zero =>
    intro k
    simp [completions]
  | succ r ih =>
    intro k
    have hm : (List.prod ∘ fun c : List ℕ => k :: c) = fun c => k * c.prod := by
      funext c
      simp
    have e : ((completions (r + 1) k).map List.prod).sum
        = ((completions r (k + 1)).map List.prod).sum
          + k * ((completions r 1).map List.prod).sum := by
      rw [completions, List.map_append, List.sum_append, List.map_map, hm, List.sum_map_mul_left]
    have f1 : Nat.fib (2 * (r + 1) + 1) = Nat.fib (2 * r + 1) + Nat.fib (2 * r + 2) := by
      rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 from by ring, Nat.fib_add_two]
    have f2 : Nat.fib (2 * (r + 1)) = Nat.fib (2 * r) + Nat.fib (2 * r + 1) := by
      rw [show 2 * (r + 1) = 2 * r + 2 from by ring, Nat.fib_add_two]
    have f3 : Nat.fib (2 * r + 2) = Nat.fib (2 * r) + Nat.fib (2 * r + 1) := Nat.fib_add_two
    rw [e, ih, ih, f1, f2, f3]
    ring

lemma cc_succ (n : ℕ) : coloredCount (n + 1) = Nat.fib (2 * n + 2) := by
  unfold coloredCount
  rw [show compositions (n + 1) = completions n 1 from rfl, sum_completions, one_mul, add_comm,
    ← Nat.fib_add_two]

/-- the integer valued sequences -/
def ccz (n : ℕ) : ℤ := (coloredCount n : ℤ)
def pcz (n : ℕ) : ℤ := (pairChoices n : ℤ)
def fbz (n : ℕ) : ℤ := (Nat.fib n : ℤ)
def cvz (n : ℕ) : ℤ := (fibConvolution n : ℤ)
def tpz (n : ℕ) : ℤ := (totalPairs n : ℤ)
def hz (n : ℕ) : ℤ := (Nat.fib n : ℤ) * (fibConvolution n : ℤ)

lemma ccz0 : ccz 0 = 1 := by
  unfold ccz
  exact_mod_cast (by decide : coloredCount 0 = 1)

lemma ccz1 : ccz 1 = 1 := by
  unfold ccz
  exact_mod_cast (by decide : coloredCount 1 = 1)

lemma ccz2 : ccz 2 = 3 := by
  unfold ccz
  exact_mod_cast (by decide : coloredCount 2 = 3)

lemma ccz_rec (n : ℕ) : ccz (n + 3) - 3 * ccz (n + 2) + ccz (n + 1) = 0 := by
  unfold ccz
  rw [cc_succ (n + 2), cc_succ (n + 1), cc_succ n,
    show 2 * (n + 2) + 2 = 2 * n + 6 from by ring, show 2 * (n + 1) + 2 = 2 * n + 4 from by ring]
  have a1 : Nat.fib (2 * n + 4) = Nat.fib (2 * n + 2) + Nat.fib (2 * n + 3) := Nat.fib_add_two
  have a2 : Nat.fib (2 * n + 5) = Nat.fib (2 * n + 3) + Nat.fib (2 * n + 4) := Nat.fib_add_two
  have a3 : Nat.fib (2 * n + 6) = Nat.fib (2 * n + 4) + Nat.fib (2 * n + 5) := Nat.fib_add_two
  rw [a3, a2, a1]
  push_cast
  ring

lemma pc_step (n : ℕ) : pairChoices (n + 2) = pairChoices n + (n + 1) := by
  unfold pairChoices
  rw [Finset.Nat.antidiagonal_succ_succ', Finset.sum_cons, Finset.sum_cons, Finset.sum_map]
  simp [Finset.sum_add_distrib]

lemma pcz0 : pcz 0 = 0 := by
  unfold pcz
  exact_mod_cast (by decide : pairChoices 0 = 0)

lemma pcz1 : pcz 1 = 0 := by
  unfold pcz
  exact_mod_cast (by decide : pairChoices 1 = 0)

lemma pcz_step (n : ℕ) : pcz (n + 2) = pcz n + n + 1 := by
  unfold pcz
  rw [pc_step]
  push_cast
  ring

/-! ### coefficients of products with powers of X -/

lemma H1 (u : ℕ → ℤ) (d m : ℕ) (h : m < d) : coeff m (X ^ d * mk u) = 0 := by
  rw [coeff_X_pow_mul', if_neg (by omega)]

lemma H3 (u : ℕ → ℤ) (d m k : ℕ) (h : m = k + d) : coeff m (X ^ d * mk u) = u k := by
  subst h
  rw [coeff_X_pow_mul, coeff_mk]

lemma c2 : (C (2 : ℤ) : ℤ⟦X⟧) = 2 := map_ofNat C 2
lemma c3 : (C (3 : ℤ) : ℤ⟦X⟧) = 3 := map_ofNat C 3
lemma c4 : (C (4 : ℤ) : ℤ⟦X⟧) = 4 := map_ofNat C 4
lemma c10 : (C (10 : ℤ) : ℤ⟦X⟧) = 10 := map_ofNat C 10

/-! ### the generating functions -/

lemma hA : mk ccz * (1 - 3 * X + X ^ 2) = 1 - 2 * X + X ^ 2 := by
  have e : mk ccz * (1 - 3 * X + X ^ 2) = mk ccz - C 3 * (X ^ 1 * mk ccz) + X ^ 2 * mk ccz := by
    rw [c3]
    ring
  have e' : (1 - 2 * X + X ^ 2 : ℤ⟦X⟧) = 1 - C 2 * X ^ 1 + X ^ 2 := by
    rw [c2]
    ring
  rw [e, e']
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mk, coeff_one, coeff_X_pow]
  rcases Nat.lt_or_ge n 3 with h | h
  · interval_cases n
    · rw [H1 _ 1 0 (by norm_num), H1 _ 2 0 (by norm_num), ccz0]
      norm_num
    · rw [H3 _ 1 1 0 rfl, H1 _ 2 1 (by norm_num), ccz0, ccz1]
      norm_num
    · rw [H3 _ 1 2 1 rfl, H3 _ 2 2 0 rfl, ccz0, ccz1, ccz2]
      norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [H3 _ 1 (m + 3) (m + 2) rfl, H3 _ 2 (m + 3) (m + 1) rfl, if_neg (by omega), if_neg (by omega),
      if_neg (by omega)]
    linarith [ccz_rec m]

lemma hP : mk pcz * (1 - 2 * X + 2 * X ^ 3 - X ^ 4) = X ^ 2 := by
  have e : mk pcz * (1 - 2 * X + 2 * X ^ 3 - X ^ 4)
      = mk pcz - C 2 * (X ^ 1 * mk pcz) + C 2 * (X ^ 3 * mk pcz) - X ^ 4 * mk pcz := by
    rw [c2]
    ring
  rw [e]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mk, coeff_X_pow]
  rcases Nat.lt_or_ge n 4 with h | h
  · have p2 := pcz_step 0
    have p3 := pcz_step 1
    rw [pcz0] at p2
    rw [pcz1] at p3
    interval_cases n
    · rw [H1 _ 1 0 (by norm_num), H1 _ 3 0 (by norm_num), H1 _ 4 0 (by norm_num), pcz0]
      norm_num
    · rw [H3 _ 1 1 0 rfl, H1 _ 3 1 (by norm_num), H1 _ 4 1 (by norm_num), pcz0, pcz1]
      norm_num
    · rw [H3 _ 1 2 1 rfl, H1 _ 3 2 (by norm_num), H1 _ 4 2 (by norm_num), pcz1, p2]
      norm_num
    · rw [H3 _ 1 3 2 rfl, H3 _ 3 3 0 rfl, H1 _ 4 3 (by norm_num), pcz0, p2, p3]
      norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    rw [H3 _ 1 (m + 4) (m + 3) rfl, H3 _ 3 (m + 4) (m + 1) rfl, H3 _ 4 (m + 4) m rfl,
      if_neg (by omega)]
    have q1 := pcz_step m
    have q2 := pcz_step (m + 1)
    have q3 := pcz_step (m + 2)
    push_cast at q2 q3
    linarith

lemma hF : mk fbz * (1 - X - X ^ 2) = X ^ 1 := by
  have e : mk fbz * (1 - X - X ^ 2) = mk fbz - X ^ 1 * mk fbz - X ^ 2 * mk fbz := by ring
  rw [e]
  ext n
  simp only [map_sub, coeff_mk, coeff_X_pow]
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n
    · rw [H1 _ 1 0 (by norm_num), H1 _ 2 0 (by norm_num)]
      simp [fbz]
    · rw [H3 _ 1 1 0 rfl, H1 _ 2 1 (by norm_num)]
      simp [fbz]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [H3 _ 1 (m + 2) (m + 1) rfl, H3 _ 2 (m + 2) m rfl, if_neg (by omega)]
    unfold fbz
    rw [Nat.fib_add_two]
    push_cast
    ring

lemma hC : mk cvz = mk fbz * mk fbz := by
  ext n
  rw [coeff_mul, coeff_mk]
  unfold cvz fibConvolution
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_mk, coeff_mk]
  rfl

lemma hC2 : mk cvz * (1 - 2 * X - X ^ 2 + 2 * X ^ 3 + X ^ 4) = X ^ 2 := by
  rw [hC]
  linear_combination (mk fbz * (1 - X - X ^ 2) + X ^ 1) * hF

lemma cv_rec (n : ℕ) :
    cvz (n + 4) - 2 * cvz (n + 3) - cvz (n + 2) + 2 * cvz (n + 1) + cvz n = 0 := by
  have e : mk cvz * (1 - 2 * X - X ^ 2 + 2 * X ^ 3 + X ^ 4)
      = mk cvz - C 2 * (X ^ 1 * mk cvz) - X ^ 2 * mk cvz + C 2 * (X ^ 3 * mk cvz)
        + X ^ 4 * mk cvz := by
    rw [c2]
    ring
  have h := congrArg (coeff (n + 4)) hC2
  rw [e] at h
  simp only [map_add, map_sub, coeff_C_mul, coeff_mk, coeff_X_pow] at h
  rw [H3 _ 1 (n + 4) (n + 3) rfl, H3 _ 2 (n + 4) (n + 2) rfl, H3 _ 3 (n + 4) (n + 1) rfl,
    H3 _ 4 (n + 4) n rfl, if_neg (by omega)] at h
  linarith

lemma hT : mk tpz = mk ccz * (mk pcz * mk ccz) := by
  ext n
  rw [coeff_mul, coeff_mk]
  unfold tpz totalPairs
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_mk, coeff_mul]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [coeff_mk, coeff_mk]
  rfl

lemma one_sub_X_ne : (1 - X : ℤ⟦X⟧) ≠ 0 := by
  intro h
  have h1 := congrArg constantCoeff h
  rw [map_sub, map_one, constantCoeff_X, map_zero] at h1
  norm_num at h1

lemma hTL : mk tpz * (1 - 4 * X + 10 * X ^ 3 - 4 * X ^ 5 + X ^ 6) = X ^ 2 - X ^ 4 := by
  have h : (mk tpz * (1 - 4 * X + 10 * X ^ 3 - 4 * X ^ 5 + X ^ 6) - (X ^ 2 - X ^ 4))
      * (1 - X) ^ 4 = 0 := by
    rw [hT]
    linear_combination (1 - X ^ 2) * ((mk ccz * (1 - 3 * X + X ^ 2) + (1 - 2 * X + X ^ 2))
      * mk pcz * (1 - 2 * X + 2 * X ^ 3 - X ^ 4) * hA + (1 - 2 * X + X ^ 2) ^ 2 * hP)
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (pow_ne_zero 4 one_sub_X_ne))

lemma tp_rec (n : ℕ) :
    tpz (n + 6) - 4 * tpz (n + 5) + 10 * tpz (n + 3) - 4 * tpz (n + 1) + tpz n = 0 := by
  have e : mk tpz * (1 - 4 * X + 10 * X ^ 3 - 4 * X ^ 5 + X ^ 6)
      = mk tpz - C 4 * (X ^ 1 * mk tpz) + C 10 * (X ^ 3 * mk tpz) - C 4 * (X ^ 5 * mk tpz)
        + X ^ 6 * mk tpz := by
    rw [c4, c10]
    ring
  have h := congrArg (coeff (n + 6)) hTL
  rw [e] at h
  simp only [map_add, map_sub, coeff_C_mul, coeff_mk, coeff_X_pow] at h
  rw [H3 _ 1 (n + 6) (n + 5) rfl, H3 _ 3 (n + 6) (n + 3) rfl, H3 _ 5 (n + 6) (n + 1) rfl,
    H3 _ 6 (n + 6) n rfl, if_neg (by omega), if_neg (by omega)] at h
  linarith

lemma hz_rec (n : ℕ) :
    hz (n + 6) - 4 * hz (n + 5) + 10 * hz (n + 3) - 4 * hz (n + 1) + hz n = 0 := by
  have f2 : (Nat.fib (n + 2) : ℤ) = Nat.fib n + Nat.fib (n + 1) := by
    rw [Nat.fib_add_two]
    push_cast
    ring
  have f3 : (Nat.fib (n + 3) : ℤ) = Nat.fib (n + 1) + Nat.fib (n + 2) := by
    rw [Nat.fib_add_two]
    push_cast
    ring
  have f4 : (Nat.fib (n + 4) : ℤ) = Nat.fib (n + 2) + Nat.fib (n + 3) := by
    rw [Nat.fib_add_two]
    push_cast
    ring
  have f5 : (Nat.fib (n + 5) : ℤ) = Nat.fib (n + 3) + Nat.fib (n + 4) := by
    rw [Nat.fib_add_two]
    push_cast
    ring
  have f6 : (Nat.fib (n + 6) : ℤ) = Nat.fib (n + 4) + Nat.fib (n + 5) := by
    rw [Nat.fib_add_two]
    push_cast
    ring
  have g4 : cvz (n + 4) - 2 * cvz (n + 3) - cvz (n + 2) + 2 * cvz (n + 1) + cvz n = 0 := cv_rec n
  have g5 : cvz (n + 5) - 2 * cvz (n + 4) - cvz (n + 3) + 2 * cvz (n + 2) + cvz (n + 1) = 0 :=
    cv_rec (n + 1)
  have g6 : cvz (n + 6) - 2 * cvz (n + 5) - cvz (n + 4) + 2 * cvz (n + 3) + cvz (n + 2) = 0 :=
    cv_rec (n + 2)
  have k4 : cvz (n + 4) = 2 * cvz (n + 3) + cvz (n + 2) - 2 * cvz (n + 1) - cvz n := by linarith
  have k5 : cvz (n + 5) = 2 * cvz (n + 4) + cvz (n + 3) - 2 * cvz (n + 2) - cvz (n + 1) := by
    linarith
  have k6 : cvz (n + 6) = 2 * cvz (n + 5) + cvz (n + 4) - 2 * cvz (n + 3) - cvz (n + 2) := by
    linarith
  have e : ∀ m, hz m = (Nat.fib m : ℤ) * cvz m := fun m => rfl
  rw [e, e, e, e, e, k6, k5, k4, f6, f5, f4, f3, f2]
  ring

lemma base (k : ℕ) (h : totalPairs k = Nat.fib k * fibConvolution k) : tpz k = hz k := by
  unfold tpz hz
  exact_mod_cast h

lemma all_eq : ∀ n : ℕ, tpz n = hz n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 6 with h | h
    · interval_cases n
      · exact base 0 (by decide)
      · exact base 1 (by decide)
      · exact base 2 (by decide)
      · exact base 3 (by decide)
      · exact base 4 (by decide)
      · exact base 5 (by decide)
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      have r1 := tp_rec m
      have r2 := hz_rec m
      have i5 := ih (m + 5) (by omega)
      have i3 := ih (m + 3) (by omega)
      have i1 := ih (m + 1) (by omega)
      have i0 := ih m (by omega)
      linarith

end OMA.P

theorem OMA.solution : type_of% @OMA.S_oeis_a372015.main := by
  intro n
  have h := OMA.P.all_eq (n + 1)
  unfold OMA.P.tpz OMA.P.hz at h
  exact_mod_cast h
