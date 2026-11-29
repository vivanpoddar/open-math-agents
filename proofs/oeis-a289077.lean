import OMAStatements.S_oeis_a289077
import Mathlib

open OMA.S_oeis_a289077

namespace OMA.P

/-- Prefix (before the final run of ones) of the seven block types. -/
def pfx : ℕ → List Bool
  | 0 => [false, false, true, false, false]
  | 1 => [false, false, false]
  | 2 => [false, false, false, false, true, false, false]
  | 3 => [false, false, true, false]
  | 4 => [false, false, false, false, true, false]
  | 5 => [false]
  | _ => [false, false]

/-- The block of type `b.1` whose final run has `b.2 + 2` ones. -/
def blk (b : ℕ × ℕ) : List Bool := pfx b.1 ++ List.replicate (b.2 + 2) true

/-- The morphism on blocks. -/
def sig : ℕ × ℕ → List (ℕ × ℕ)
  | (0, j) => [(1, 0), (3, j)]
  | (1, j) => [(4, j)]
  | (2, j) => [(2, 0), (3, j)]
  | (3, j) => [(1, 0), (5, j + 1)]
  | (4, j) => [(2, 0), (5, j + 1)]
  | (5, j) => [(6, j)]
  | (_, j) => [(1, j + 1)]

def interp : List (ℕ × ℕ) → List Bool
  | [] => []
  | b :: l => blk b ++ interp l

def sigL : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | b :: l => sig b ++ sigL l

/-- The six tails. -/
def tstr : ℕ → List Bool
  | 0 => [false, false, true, false, false]
  | 1 => [false, false, true, false]
  | 2 => [false]
  | 3 => [false, false]
  | 4 => [false, false, false]
  | _ => [false, false, false, false, true, false]

def tb : ℕ → List (ℕ × ℕ)
  | 0 => [(1, 0)]
  | 1 => [(1, 0)]
  | 2 => []
  | 3 => []
  | 4 => []
  | _ => [(2, 0)]

def nxt : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | _ => 2

def H : List Bool := [false, false, true, false, true, false, false, true, false, false, false, true]

def St : ℕ → List (ℕ × ℕ) × ℕ
  | 0 => ([], 0)
  | m + 1 => ((0, 1) :: (sigL (St m).1 ++ tb (St m).2), nxt (St m).2)

lemma rep_snoc (k : ℕ) (Z : List Bool) :
    List.replicate k true ++ (true :: Z) = List.replicate (k + 1) true ++ Z := by
  rw [List.replicate_succ', List.append_assoc]
  rfl

lemma rep_cons (k : ℕ) (Z : List Bool) :
    List.replicate (k + 1) true ++ Z = true :: (List.replicate k true ++ Z) := by
  rw [List.replicate_succ]
  rfl

lemma ones (k : ℕ) (Z : List Bool) :
    OMA.S_oeis_a289077.rewrite (List.replicate (k + 1) true ++ Z) = List.replicate k true ++ OMA.S_oeis_a289077.rewrite (true :: Z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rep_cons (k + 1), rep_cons k]
    have e : OMA.S_oeis_a289077.rewrite (true :: true :: (List.replicate k true ++ Z)) =
        true :: OMA.S_oeis_a289077.rewrite (true :: (List.replicate k true ++ Z)) := by
      simp only [OMA.S_oeis_a289077.rewrite]
    rw [e, ← rep_cons k, ih, rep_cons k]

lemma zero_ones (k : ℕ) (Z : List Bool) :
    OMA.S_oeis_a289077.rewrite (false :: (List.replicate (k + 2) true ++ Z)) =
      [false, true, true] ++ (List.replicate k true ++ OMA.S_oeis_a289077.rewrite (true :: Z)) := by
  rw [rep_cons (k + 1)]
  have e : OMA.S_oeis_a289077.rewrite (false :: true :: (List.replicate (k + 1) true ++ Z)) =
      [false, true, true] ++ OMA.S_oeis_a289077.rewrite (List.replicate (k + 1) true ++ Z) := by
    simp only [OMA.S_oeis_a289077.rewrite]
  rw [e, ones]

lemma key (i j : ℕ) (Z Z' : List Bool) (h : OMA.S_oeis_a289077.rewrite (true :: Z) = true :: Z') :
    OMA.S_oeis_a289077.rewrite (true :: (blk (i, j) ++ Z)) = true :: (interp (sig (i, j)) ++ Z') := by
  rcases i with _ | _ | _ | _ | _ | _ | i
  · simp only [blk, pfx, sig, interp, List.cons_append, List.nil_append, List.append_assoc, OMA.S_oeis_a289077.rewrite]
    rw [ones (j + 1), h, rep_snoc]
    all_goals simp [rep_cons]
  · simp only [blk, pfx, sig, interp, List.cons_append, List.nil_append, List.append_assoc, OMA.S_oeis_a289077.rewrite]
    rw [ones (j + 1), h, rep_snoc]
    all_goals simp [rep_cons]
  · simp only [blk, pfx, sig, interp, List.cons_append, List.nil_append, List.append_assoc, OMA.S_oeis_a289077.rewrite]
    rw [ones (j + 1), h, rep_snoc]
    all_goals simp [rep_cons]
  · simp only [blk, pfx, sig, interp, List.cons_append, List.nil_append, List.append_assoc, OMA.S_oeis_a289077.rewrite]
    rw [zero_ones j, h, rep_snoc]
    all_goals simp [rep_cons]
  · simp only [blk, pfx, sig, interp, List.cons_append, List.nil_append, List.append_assoc, OMA.S_oeis_a289077.rewrite]
    rw [zero_ones j, h, rep_snoc]
    all_goals simp [rep_cons]
  · simp only [blk, pfx, sig, interp, List.cons_append, List.nil_append, List.append_assoc, OMA.S_oeis_a289077.rewrite]
    rw [ones (j + 1), h, rep_snoc]
    all_goals simp [rep_cons]
  · simp only [blk, pfx, sig, interp, List.cons_append, List.nil_append, List.append_assoc, OMA.S_oeis_a289077.rewrite]
    rw [zero_ones j, h, rep_snoc]
    all_goals simp [rep_cons]

lemma interp_append (u v : List (ℕ × ℕ)) : interp (u ++ v) = interp u ++ interp v := by
  induction u with
  | nil => rfl
  | cons b l ih => simp [interp, ih]

lemma chain (l : List (ℕ × ℕ)) (Z Z' : List Bool) (h : OMA.S_oeis_a289077.rewrite (true :: Z) = true :: Z') :
    OMA.S_oeis_a289077.rewrite (true :: (interp l ++ Z)) = true :: (interp (sigL l) ++ Z') := by
  induction l with
  | nil => simpa [interp, sigL] using h
  | cons b l ih =>
    obtain ⟨i, j⟩ := b
    show OMA.S_oeis_a289077.rewrite (true :: ((blk (i, j) ++ interp l) ++ Z)) = true :: (interp (sig (i, j) ++ sigL l) ++ Z')
    rw [List.append_assoc, key i j _ _ ih, interp_append, List.append_assoc]

lemma head (X : List Bool) :
    OMA.S_oeis_a289077.rewrite (H ++ true :: X) = H ++ true :: ([false, false, true, false, false, true, true] ++ OMA.S_oeis_a289077.rewrite (true :: X)) := by
  simp [H, OMA.S_oeis_a289077.rewrite]

lemma tail (t : ℕ) : OMA.S_oeis_a289077.rewrite (true :: tstr t) = true :: (interp (tb t) ++ tstr (nxt t)) := by
  rcases t with _ | _ | _ | _ | _ | t <;>
    simp [tstr, tb, nxt, interp, blk, pfx, OMA.S_oeis_a289077.rewrite, List.replicate]

lemma word_eq (m : ℕ) : word (m + 4) = H ++ true :: (interp (St m).1 ++ tstr (St m).2) := by
  induction m with
  | zero => simp [word, OMA.S_oeis_a289077.rewrite, H, St, interp, tstr]
  | succ m ih =>
    show OMA.S_oeis_a289077.rewrite (word (m + 4)) = _
    rw [ih, head, chain _ _ _ (tail (St m).2)]
    simp [St, interp, interp_append, blk, pfx, List.replicate, List.append_assoc]

def tot (ω : ℕ → ℤ) : List (ℕ × ℕ) → ℤ
  | [] => 0
  | b :: l => ω b.1 + b.2 + tot ω l

def Wb : ℕ → ℕ → ℤ
  | 0, i => ((pfx i).length : ℤ) + 2
  | m + 1, i => tot (Wb m) (sig (i, 0))

def Wt : ℕ → ℕ → ℤ
  | 0, t => ((tstr t).length : ℤ)
  | m + 1, t => tot (Wb m) (tb t) + Wt m (nxt t)

def cc : ℕ → ℤ
  | 0 => 13
  | m + 1 => cc m + Wb m 0 + 1

def Lam (k : ℕ) (s : List (ℕ × ℕ) × ℕ) : ℤ := cc k + tot (Wb k) s.1 + Wt k s.2

lemma tot_append (ω : ℕ → ℤ) (u v : List (ℕ × ℕ)) : tot ω (u ++ v) = tot ω u + tot ω v := by
  induction u with
  | nil => simp [tot]
  | cons b l ih => simp [tot, ih]; ring

lemma tot_sig (ω : ℕ → ℤ) (i j : ℕ) : tot ω (sig (i, j)) = tot ω (sig (i, 0)) + j := by
  rcases i with _ | _ | _ | _ | _ | _ | i <;> simp [sig, tot] <;> ring

lemma tot_sigL (k : ℕ) (l : List (ℕ × ℕ)) : tot (Wb k) (sigL l) = tot (Wb (k + 1)) l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨i, j⟩ := b
    show tot (Wb k) (sig (i, j) ++ sigL l) = tot (Wb k) (sig (i, 0)) + (j : ℤ) + tot (Wb (k + 1)) l
    rw [tot_append, ih, tot_sig]

lemma Lam_step (k m : ℕ) : Lam k (St (m + 1)) = Lam (k + 1) (St m) := by
  show cc k + tot (Wb k) ((0, 1) :: (sigL (St m).1 ++ tb (St m).2)) + Wt k (nxt (St m).2) =
    cc k + Wb k 0 + 1 + tot (Wb (k + 1)) (St m).1 + (tot (Wb k) (tb (St m).2) + Wt k (nxt (St m).2))
  have e : tot (Wb k) ((0, 1) :: (sigL (St m).1 ++ tb (St m).2)) =
      Wb k 0 + 1 + tot (Wb k) (sigL (St m).1 ++ tb (St m).2) := by
    simp [tot]
  rw [e, tot_append, tot_sigL]
  ring

lemma Lam_shift (m : ℕ) : ∀ k : ℕ, Lam k (St m) = Lam (k + m) (St 0) := by
  induction m with
  | zero => intro k; rfl
  | succ m ih =>
    intro k
    rw [Lam_step, ih, show k + 1 + m = k + (m + 1) by ring]

lemma len_interp (l : List (ℕ × ℕ)) : ((interp l).length : ℤ) = tot (Wb 0) l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨i, j⟩ := b
    show (((blk (i, j) ++ interp l).length : ℕ) : ℤ) = ((pfx i).length : ℤ) + 2 + (j : ℤ) + tot (Wb 0) l
    rw [List.length_append, Nat.cast_add, ih]
    simp [blk]
    ring

lemma len_word (m : ℕ) : ((word (m + 4)).length : ℤ) = cc m + Wt m 0 := by
  have h1 : ((word (m + 4)).length : ℤ) = Lam 0 (St m) := by
    rw [word_eq]
    show _ = (13 : ℤ) + tot (Wb 0) (St m).1 + ((tstr (St m).2).length : ℤ)
    rw [← len_interp]
    simp [H]
    ring
  rw [h1, Lam_shift, zero_add]
  simp [Lam, St, tot]

lemma sC (m : ℕ) : cc (m + 1) = cc m + Wb m 0 + 1 := rfl
lemma sB0 (m : ℕ) : Wb (m + 1) 0 = Wb m 1 + Wb m 3 := by simp [Wb, sig, tot]
lemma sB1 (m : ℕ) : Wb (m + 1) 1 = Wb m 4 := by simp [Wb, sig, tot]
lemma sB2 (m : ℕ) : Wb (m + 1) 2 = Wb m 2 + Wb m 3 := by simp [Wb, sig, tot]
lemma sB3 (m : ℕ) : Wb (m + 1) 3 = Wb m 1 + Wb m 5 + 1 := by simp [Wb, sig, tot]; ring
lemma sB4 (m : ℕ) : Wb (m + 1) 4 = Wb m 2 + Wb m 5 + 1 := by simp [Wb, sig, tot]; ring
lemma sB5 (m : ℕ) : Wb (m + 1) 5 = Wb m 6 := by simp [Wb, sig, tot]
lemma sB6 (m : ℕ) : Wb (m + 1) 6 = Wb m 1 + 1 := by simp [Wb, sig, tot]
lemma sT0 (m : ℕ) : Wt (m + 1) 0 = Wb m 1 + Wt m 1 := by simp [Wt, tb, nxt, tot]
lemma sT1 (m : ℕ) : Wt (m + 1) 1 = Wb m 1 + Wt m 2 := by simp [Wt, tb, nxt, tot]
lemma sT2 (m : ℕ) : Wt (m + 1) 2 = Wt m 3 := by simp [Wt, tb, nxt, tot]
lemma sT3 (m : ℕ) : Wt (m + 1) 3 = Wt m 4 := by simp [Wt, tb, nxt, tot]
lemma sT4 (m : ℕ) : Wt (m + 1) 4 = Wt m 5 := by simp [Wt, tb, nxt, tot]
lemma sT5 (m : ℕ) : Wt (m + 1) 5 = Wb m 2 + Wt m 2 := by simp [Wt, tb, nxt, tot]

set_option maxHeartbeats 1600000 in
lemma inv (m : ℕ) :
    (-cc m - Wb m 0 + Wb m 1 + Wb m 2 + Wb m 3 = 0) ∧
    (-cc m + Wb m 1 + Wb m 4 = 0) ∧
    (-Wb m 0 - Wb m 1 + Wb m 2 + Wb m 5 = 0) ∧
    (-cc m + Wb m 2 + Wb m 6 = 0) ∧
    (-Wb m 1 + Wb m 2 - Wt m 0 + Wt m 2 = 0) ∧
    (Wb m 0 - Wb m 1 - Wt m 1 + Wt m 3 = 0) ∧
    (Wb m 0 - Wb m 1 - Wt m 0 + Wt m 4 = 0) ∧
    (Wb m 0 - Wb m 2 - Wt m 1 + Wt m 5 = 0) ∧
    (-cc m - Wt m 0 + reference (m + 4) = 0) ∧
    (-cc m + Wb m 1 + 2 * Wb m 2 - Wt m 0 + 2 * Wt m 1 - 2 * reference (m + 5) + reference (m + 6) = 0) ∧
    (cc m + 2 * Wb m 0 + 3 * Wb m 1 + 2 * Wb m 2 + 4 * Wt m 1 - 5 * reference (m + 5) + reference (m + 7) = 0) ∧
    (2 * cc m + 4 * Wb m 0 + 7 * Wb m 1 + 4 * Wb m 2 - Wt m 0 + 9 * Wt m 1 - 9 * reference (m + 5) + reference (m + 8) = 0) ∧
    (6 * cc m + 8 * Wb m 0 + 13 * Wb m 1 + 5 * Wb m 2 + 15 * Wt m 1 - 16 * reference (m + 5) + reference (m + 9) = 0) ∧
    (10 * cc m + 13 * Wb m 0 + 22 * Wb m 1 + 9 * Wb m 2 - Wt m 0 + 26 * Wt m 1 - 26 * reference (m + 5) + reference (m + 10) = 0) ∧
    (cc m + Wb m 0 + Wb m 1 + Wt m 1 - reference (m + 5) + 1 = 0) := by
  induction m with
  | zero => refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  | succ m ih =>
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := ih
    have sC := sC m
    have sB0 := sB0 m
    have sB1 := sB1 m
    have sB2 := sB2 m
    have sB3 := sB3 m
    have sB4 := sB4 m
    have sB5 := sB5 m
    have sB6 := sB6 m
    have sT0 := sT0 m
    have sT1 := sT1 m
    have sT2 := sT2 m
    have sT3 := sT3 m
    have sT4 := sT4 m
    have sT5 := sT5 m
    have sR : reference (m + 11) = 2 * reference (m + 10) + reference (m + 9) - 4 * reference (m + 8)
        + 2 * reference (m + 7) + reference (m + 6) - 2 * reference (m + 5) + reference (m + 4) := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show -cc (m + 1) - Wb (m + 1) 0 + Wb (m + 1) 1 + Wb (m + 1) 2 + Wb (m + 1) 3 = 0
      linear_combination (-1) * sC + (-1) * sB0 + (1) * sB1 + (1) * sB2 + (1) * sB3 + (1) * h1 + (1) * h2
    · show -cc (m + 1) + Wb (m + 1) 1 + Wb (m + 1) 4 = 0
      linear_combination (-1) * sC + (1) * sB1 + (1) * sB4 + (1) * h1 + (1) * h2
    · show -Wb (m + 1) 0 - Wb (m + 1) 1 + Wb (m + 1) 2 + Wb (m + 1) 5 = 0
      linear_combination (-1) * sB0 + (-1) * sB1 + (1) * sB2 + (1) * sB5 + (-1) * h1 + (1) * h3
    · show -cc (m + 1) + Wb (m + 1) 2 + Wb (m + 1) 6 = 0
      linear_combination (-1) * sC + (1) * sB2 + (1) * sB6 + (1) * h0
    · show -Wb (m + 1) 1 + Wb (m + 1) 2 - Wt (m + 1) 0 + Wt (m + 1) 2 = 0
      linear_combination (-1) * sB1 + (1) * sB2 + (-1) * sT0 + (1) * sT2 + (1) * h0 + (-1) * h1 + (1) * h5
    · show Wb (m + 1) 0 - Wb (m + 1) 1 - Wt (m + 1) 1 + Wt (m + 1) 3 = 0
      linear_combination (1) * sB0 + (-1) * sB1 + (-1) * sT1 + (1) * sT3 + (1) * h0 + (-1) * h1 + (-1) * h4 + (1) * h6
    · show Wb (m + 1) 0 - Wb (m + 1) 1 - Wt (m + 1) 0 + Wt (m + 1) 4 = 0
      linear_combination (1) * sB0 + (-1) * sB1 + (-1) * sT0 + (1) * sT4 + (1) * h0 + (-1) * h1 + (1) * h7
    · show Wb (m + 1) 0 - Wb (m + 1) 2 - Wt (m + 1) 1 + Wt (m + 1) 5 = 0
      linear_combination (1) * sB0 + (-1) * sB2 + (-1) * sT1 + (1) * sT5
    · show -cc (m + 1) - Wt (m + 1) 0 + reference (m + 5) = 0
      linear_combination (-1) * sC + (-1) * sT0 + (-1) * h14
    · show -cc (m + 1) + Wb (m + 1) 1 + 2 * Wb (m + 1) 2 - Wt (m + 1) 0 + 2 * Wt (m + 1) 1 - 2 * reference (m + 6) + reference (m + 7) = 0
      linear_combination (-1) * sC + (1) * sB1 + (2) * sB2 + (-1) * sT0 + (2) * sT1 + (2) * h0 + (1) * h1 + (2) * h4 + (-2) * h9 + (1) * h10 + (-1) * h14
    · show cc (m + 1) + 2 * Wb (m + 1) 0 + 3 * Wb (m + 1) 1 + 2 * Wb (m + 1) 2 + 4 * Wt (m + 1) 1 - 5 * reference (m + 6) + reference (m + 8) = 0
      linear_combination (1) * sC + (2) * sB0 + (3) * sB1 + (2) * sB2 + (4) * sT1 + (4) * h0 + (3) * h1 + (4) * h4 + (-5) * h9 + (1) * h11 + (1) * h14
    · show 2 * cc (m + 1) + 4 * Wb (m + 1) 0 + 7 * Wb (m + 1) 1 + 4 * Wb (m + 1) 2 - Wt (m + 1) 0 + 9 * Wt (m + 1) 1 - 9 * reference (m + 6) + reference (m + 9) = 0
      linear_combination (2) * sC + (4) * sB0 + (7) * sB1 + (4) * sB2 + (-1) * sT0 + (9) * sT1 + (8) * h0 + (7) * h1 + (9) * h4 + (-9) * h9 + (1) * h12 + (2) * h14
    · show 6 * cc (m + 1) + 8 * Wb (m + 1) 0 + 13 * Wb (m + 1) 1 + 5 * Wb (m + 1) 2 + 15 * Wt (m + 1) 1 - 16 * reference (m + 6) + reference (m + 10) = 0
      linear_combination (6) * sC + (8) * sB0 + (13) * sB1 + (5) * sB2 + (15) * sT1 + (13) * h0 + (13) * h1 + (15) * h4 + (-16) * h9 + (1) * h13 + (6) * h14
    · show 10 * cc (m + 1) + 13 * Wb (m + 1) 0 + 22 * Wb (m + 1) 1 + 9 * Wb (m + 1) 2 - Wt (m + 1) 0 + 26 * Wt (m + 1) 1 - 26 * reference (m + 6) + reference (m + 11) = 0
      linear_combination (10) * sC + (13) * sB0 + (22) * sB1 + (9) * sB2 + (-1) * sT0 + (26) * sT1 + (1) * sR + (22) * h0 + (22) * h1 + (26) * h4 + (1) * h8 + (-25) * h9 + (2) * h10 + (-4) * h11 + (1) * h12 + (2) * h13 + (10) * h14
    · show cc (m + 1) + Wb (m + 1) 0 + Wb (m + 1) 1 + Wt (m + 1) 1 - reference (m + 6) + 1 = 0
      linear_combination (1) * sC + (1) * sB0 + (1) * sB1 + (1) * sT1 + (1) * h0 + (1) * h1 + (1) * h4 + (-1) * h9 + (2) * h14

end OMA.P

open OMA.P

theorem OMA.solution : type_of% @OMA.S_oeis_a289077.main := by
  intro n
  rcases Nat.lt_or_ge n 4 with h | h
  · interval_cases n <;> decide
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    rw [len_word]
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := inv m
    linarith
