import OMAStatements.S_oeis_a064091
import Mathlib

/-!
Proof of Mathar's recurrence for A064091 (generalized Catalan numbers C(8; n)).

Write t(N, m) = (N + 1 - m) / (N + 1) * binomial(N + m, m) for the ballot numbers, so that
a(N + 1) = Sum_(m <= N) t(N, m) x^m with x = 8. The ballot recurrence
t(N + 1, m + 1) = t(N + 1, m) + t(N, m + 1) telescopes to
(x - 1) a(n + 1) + a(n) = Catalan(n) x^(n + 1), and the Catalan recurrence
(n + 2) Catalan(n + 1) = (4 n + 2) Catalan(n) then gives the stated recurrence.
-/

namespace OMA.GC


open Finset

/-- The ballot numbers (N + 1 - m) / (N + 1) * binomial(N + m, m). -/
def t (N m : ℕ) : ℚ := ((N : ℚ) + 1 - m) * ((N + m).choose m : ℚ) / ((N : ℚ) + 1)

/-- The ballot polynomial of row N. -/
def P (x : ℚ) (N : ℕ) : ℚ := ∑ m ∈ range (N + 1), t N m * x ^ m

/-- The generalized Catalan numbers C(x; n), by the sum formula of the OEIS entries. -/
def A (x : ℚ) (n : ℕ) : ℚ :=
  if n = 0 then 1
  else (∑ m ∈ Finset.range n, ((n : ℚ) - m) * ((n - 1 + m).choose m : ℚ) * x ^ m) / n

lemma A_succ (x : ℚ) (N : ℕ) : A x (N + 1) = P x N := by
  unfold A P t
  rw [if_neg (Nat.succ_ne_zero N), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m _
  simp only [Nat.add_sub_cancel]
  push_cast
  ring

lemma t_zero (N : ℕ) : t N 0 = 1 := by
  have hne : (N : ℚ) + 1 ≠ 0 := by positivity
  unfold t
  simp
  exact hne

lemma t_top (N : ℕ) : t N (N + 1) = 0 := by
  unfold t
  push_cast
  simp

lemma t_diag (N : ℕ) : t N N = (catalan N : ℚ) := by
  have h : ((N : ℚ) + 1) * catalan N = ((N + N).choose N : ℚ) := by
    have := succ_mul_catalan_eq_centralBinom N
    rw [Nat.centralBinom, two_mul] at this
    exact_mod_cast this
  have hne : (N : ℚ) + 1 ≠ 0 := by positivity
  unfold t
  rw [← h]
  field_simp
  ring

lemma t_rec (N m : ℕ) : t (N + 1) (m + 1) = t (N + 1) m + t N (m + 1) := by
  have e1 : N + 1 + (m + 1) = (N + 1 + m) + 1 := by omega
  have e2 : N + (m + 1) = N + 1 + m := by omega
  have hP : ((N + 1 + (m + 1)).choose (m + 1) : ℚ)
      = (N + 1 + m).choose m + (N + 1 + m).choose (m + 1) := by
    rw [e1, Nat.choose_succ_succ]
    push_cast
    ring
  have hR : ((N + 1 + m).choose (m + 1) : ℚ) * (m + 1) = (N + 1 + m).choose m * (N + 1) := by
    have := Nat.choose_succ_right_eq (N + 1 + m) m
    have e3 : N + 1 + m - m = N + 1 := by omega
    rw [e3] at this
    exact_mod_cast this
  have hN1 : (N : ℚ) + 1 ≠ 0 := by positivity
  have hN2 : (N : ℚ) + 1 + 1 ≠ 0 := by positivity
  have hv : ((N + 1 + m).choose m : ℚ) = (N + 1 + m).choose (m + 1) * (m + 1) / (N + 1) := by
    rw [eq_div_iff hN1]
    exact hR.symm
  unfold t
  rw [e2, hP, hv]
  push_cast
  field_simp
  ring

lemma P_rec (x : ℚ) (N : ℕ) :
    (x - 1) * P x (N + 1) + P x N = catalan (N + 1) * x ^ (N + 2) := by
  have h1 : x * P x (N + 1) = ∑ m ∈ range (N + 1), t (N + 1) m * x ^ (m + 1)
        + catalan (N + 1) * x ^ (N + 2) := by
    unfold P
    rw [Finset.mul_sum, Finset.sum_range_succ, t_diag]
    congr 1
    · apply Finset.sum_congr rfl
      intro m _
      ring
    · ring
  have h2 : P x (N + 1) = ∑ m ∈ range (N + 1), t (N + 1) (m + 1) * x ^ (m + 1) + 1 := by
    unfold P
    rw [Finset.sum_range_succ', t_zero]
    simp
  have h3 : P x N = ∑ m ∈ range (N + 1), t N (m + 1) * x ^ (m + 1) + 1 := by
    unfold P
    rw [Finset.sum_range_succ', t_zero, Finset.sum_range_succ, t_top]
    simp
  have h4 : ∑ m ∈ range (N + 1), t (N + 1) (m + 1) * x ^ (m + 1)
      = ∑ m ∈ range (N + 1), t (N + 1) m * x ^ (m + 1)
        + ∑ m ∈ range (N + 1), t N (m + 1) * x ^ (m + 1) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [t_rec]
    ring
  linear_combination h1 - h2 + h3 - h4

lemma A_rel (x : ℚ) (N : ℕ) :
    (x - 1) * A x (N + 1) + A x N = catalan N * x ^ (N + 1) := by
  cases N with
  | zero =>
    rw [A_succ]
    simp [P, t, A]
  | succ k =>
    rw [A_succ, A_succ]
    exact P_rec x k

lemma cat_rec (N : ℕ) :
    ((N : ℚ) + 2) * catalan (N + 1) = (4 * (N : ℚ) + 2) * catalan N := by
  have h1 := succ_mul_catalan_eq_centralBinom (N + 1)
  have h2 := succ_mul_catalan_eq_centralBinom N
  have h3 := Nat.succ_mul_centralBinom_succ N
  have hne : (N : ℚ) + 1 ≠ 0 := by positivity
  have h1' : ((N : ℚ) + 2) * catalan (N + 1) = (N + 1).centralBinom := by
    have : ((N + 1 + 1 : ℕ) : ℚ) * catalan (N + 1) = (N + 1).centralBinom := by
      exact_mod_cast h1
    push_cast at this
    linear_combination this
  have h2' : ((N : ℚ) + 1) * catalan N = N.centralBinom := by exact_mod_cast h2
  have h3' : ((N : ℚ) + 1) * (N + 1).centralBinom = 2 * (2 * N + 1) * N.centralBinom := by
    exact_mod_cast h3
  apply mul_left_cancel₀ hne
  linear_combination ((N : ℚ) + 1) * h1' + h3' - 2 * (2 * (N : ℚ) + 1) * h2'

lemma A_rec (x : ℚ) (N : ℕ) :
    (x - 1) * ((N : ℚ) + 2) * A x (N + 2)
      + (((N : ℚ) + 2) - x * (x - 1) * (4 * N + 2)) * A x (N + 1)
      - x * (4 * (N : ℚ) + 2) * A x N = 0 := by
  have h1 := A_rel x (N + 1)
  have h0 := A_rel x N
  have hc := cat_rec N
  have e : x ^ (N + 1 + 1) = x * x ^ (N + 1) := by ring
  rw [e] at h1
  linear_combination ((N : ℚ) + 2) * h1 - x * (4 * (N : ℚ) + 2) * h0 + x * x ^ (N + 1) * hc

end OMA.GC

theorem OMA.solution : type_of% @OMA.S_oeis_a064091.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
  have ha : ∀ k, OMA.S_oeis_a064091.a k = OMA.GC.A 8 k := fun k => rfl
  have h := OMA.GC.A_rec 8 N
  have e1 : N + 2 - 1 = N + 1 := by omega
  simp only [Nat.add_sub_cancel, e1, ha]
  push_cast
  linear_combination h
