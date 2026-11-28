import OMAStatements.S_oeis_a047618
import Mathlib

namespace OMA.P047618

open OMA.S_oeis_a047618

/-- The residue predicate. -/
def p (m : ℕ) : Prop := m % 8 = 0 ∨ m % 8 = 2 ∨ m % 8 = 5

instance : DecidablePred p := fun m => by
  unfold p
  infer_instance

lemma count_shift (q r : ℕ) : Nat.count (fun k => p (8 * q + k)) r = Nat.count p r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.count_succ, Nat.count_succ, ih]
    have h : p (8 * q + r) ↔ p r := by
      unfold p
      omega
    simp only [h]

lemma count_block (q : ℕ) : Nat.count p (8 * q) = 3 * q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have e : 8 * (q + 1) = 8 * q + 8 := by ring
    rw [e, Nat.count_add, ih, count_shift]
    have h8 : Nat.count p 8 = 3 := by decide
    rw [h8]
    ring

lemma count_r (q r : ℕ) : Nat.count p (8 * q + r) = 3 * q + Nat.count p r := by
  rw [Nat.count_add, count_block, count_shift]

lemma nth0 (q : ℕ) : Nat.nth p (3 * q) = 8 * q := by
  have hp : p (8 * q) := by
    unfold p
    omega
  have h := Nat.nth_count hp
  rw [count_block] at h
  exact h

lemma nth1 (q : ℕ) : Nat.nth p (3 * q + 1) = 8 * q + 2 := by
  have hp : p (8 * q + 2) := by
    unfold p
    omega
  have h := Nat.nth_count hp
  have h2 : Nat.count p 2 = 1 := by decide
  rw [count_r, h2] at h
  exact h

lemma nth2 (q : ℕ) : Nat.nth p (3 * q + 2) = 8 * q + 5 := by
  have hp : p (8 * q + 5) := by
    unfold p
    omega
  have h := Nat.nth_count hp
  have h5 : Nat.count p 5 = 2 := by decide
  rw [count_r, h5] at h
  exact h

lemma a_eq (n : ℕ) : a n = Nat.nth p (n - 1) := rfl

lemma a1 (q : ℕ) : a (3 * q + 1) = 8 * q := by
  rw [a_eq, Nat.add_sub_cancel, nth0]

lemma a2 (q : ℕ) : a (3 * q + 2) = 8 * q + 2 := by
  rw [a_eq, show 3 * q + 2 - 1 = 3 * q + 1 from by omega, nth1]

lemma a3 (q : ℕ) : a (3 * q + 3) = 8 * q + 5 := by
  rw [a_eq, show 3 * q + 3 - 1 = 3 * q + 2 from by omega, nth2]

lemma sum3 (n : ℕ) (hn : 1 ≤ n) : (a n : ℤ) + a (n + 1) + a (n + 2) = 8 * n - 1 := by
  obtain ⟨q, s, hs, hq⟩ : ∃ q s, s < 3 ∧ n = 3 * q + s + 1 :=
    ⟨(n - 1) / 3, (n - 1) % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases s
  · have e0 : n = 3 * q + 1 := by omega
    have e1 : n + 1 = 3 * q + 2 := by omega
    have e2 : n + 2 = 3 * q + 3 := by omega
    rw [e1, e2, a2, a3, e0, a1]
    push_cast
    ring
  · have e0 : n = 3 * q + 2 := by omega
    have e1 : n + 1 = 3 * q + 3 := by omega
    have e2 : n + 2 = 3 * (q + 1) + 1 := by omega
    rw [e1, e2, a3, a1, e0, a2]
    push_cast
    ring
  · have e0 : n = 3 * q + 3 := by omega
    have e1 : n + 1 = 3 * (q + 1) + 1 := by omega
    have e2 : n + 2 = 3 * (q + 1) + 2 := by omega
    rw [e1, e2, a1, a2, e0, a3]
    push_cast
    ring

end OMA.P047618

theorem OMA.solution : type_of% @OMA.S_oeis_a047618.main := by
  refine ⟨OMA.P047618.sum3, ?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have h := OMA.P047618.sum3 m (by omega)
    rw [show m + 2 - 1 = m + 1 from by omega, show m + 2 - 2 = m from by omega]
    push_cast
    linarith
  · exact OMA.P047618.a1 0
  · exact OMA.P047618.a2 0
  · exact OMA.P047618.a3 0
