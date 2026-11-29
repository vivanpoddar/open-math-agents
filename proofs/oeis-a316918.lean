import OMAStatements.S_oeis_a316918
import Mathlib

open OMA.S_oeis_a316918

namespace OMA.P

/-- State (current term, inclusive partial sum): start at 60, next term is sum / 9. -/
def st : ℕ → ℕ × ℕ
  | 0 => (60, 60)
  | n + 1 => ((st n).2 / 9, (st n).2 + (st n).2 / 9)

def f (n : ℕ) : ℕ := (st n).1

lemma st_succ (n : ℕ) : st (n + 1) = ((st n).2 / 9, (st n).2 + (st n).2 / 9) := rfl

lemma sum_eq (n : ℕ) : ∑ i ∈ Finset.range (n + 1), f i = (st n).2 := by
  induction n with
  | zero => simp [f, st]
  | succ k ih => rw [Finset.sum_range_succ, ih]; simp [f, st_succ]

lemma S_mono (n : ℕ) : (st n).2 ≤ (st (n + 1)).2 := by
  rw [st_succ]; exact Nat.le_add_right _ _

lemma S_ge60 (n : ℕ) : 60 ≤ (st n).2 := by
  induction n with
  | zero => simp [st]
  | succ k ih => exact le_trans ih (S_mono k)

lemma S_ge81 (n : ℕ) : 81 ≤ (st (n + 3)).2 := by
  induction n with
  | zero => decide
  | succ k ih => exact le_trans ih (S_mono _)

lemma f_pos (n : ℕ) : 0 < f n := by
  cases n with
  | zero => simp [f, st]
  | succ k =>
    have := S_ge60 k
    simp only [f, st_succ]; omega

lemma f_lt (n : ℕ) : f (n + 1) < f (n + 2) := by
  rcases Nat.lt_or_ge n 3 with h | h
  · interval_cases n <;> decide
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    have h81 := S_ge81 k
    show (st (k + 3 + 1)).1 < (st (k + 3 + 1 + 1)).1
    rw [st_succ (k + 3 + 1), st_succ (k + 3)]
    generalize (st (k + 3)).2 = S at h81 ⊢
    dsimp only
    omega

lemma g_mono : StrictMono (fun n => f (n + 1)) := strictMono_nat_of_lt_succ f_lt

lemma f_ne60 (n : ℕ) : f (n + 1) ≠ 60 := by
  rcases Nat.lt_or_ge n 22 with h | h
  · have h1 : f (n + 1) ≤ f (21 + 1) := g_mono.monotone (Nat.le_of_lt_succ h)
    have h58 : f (21 + 1) = 58 := by decide
    omega
  · have h1 : f (22 + 1) ≤ f (n + 1) := g_mono.monotone h
    have h64 : f (22 + 1) = 64 := by decide
    omega

lemma f_inj : Function.Injective f := by
  intro i j hij
  rcases i with _ | i <;> rcases j with _ | j
  · rfl
  · exact absurd hij.symm (by rw [show f 0 = 60 from rfl]; exact f_ne60 j)
  · exact absurd hij (by rw [show f 0 = 60 from rfl]; exact f_ne60 i)
  · have : i = j := g_mono.injective hij
    omega

lemma pre (n : ℕ) : dec (f n) <+: dec (∑ i ∈ Finset.range (n + 1), f i) := by
  rw [sum_eq]
  cases n with
  | zero => exact List.prefix_refl _
  | succ k =>
    have h60 := S_ge60 k
    have hx : f (k + 1) = (st k).2 / 9 := rfl
    have hs : (st (k + 1)).2 = (st k).2 + (st k).2 / 9 := rfl
    rw [hx, hs]
    generalize (st k).2 = S at h60
    have e : S + S / 9 = S % 9 + 10 * (S / 9) := by omega
    rw [e]
    unfold dec
    rw [Nat.digits_add 10 (by norm_num) (S % 9) (S / 9) (by omega) (Or.inr (by omega)),
      List.reverse_cons]
    exact List.prefix_append _ _

end OMA.P

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a316918.main) := by
  intro h
  have h1 := h OMA.P.f ⟨OMA.P.f_pos, OMA.P.f_inj, OMA.P.pre⟩
  have h0 : OMA.P.f 0 = 60 := rfl
  omega
