import OMAStatements.S_oeis_a372283
import Mathlib

namespace OMA.P_oeis_a372283
open OMA.S_oeis_a372283

theorem op (f : ℕ) : ∀ n : ℕ, 1 ≤ n → n ≤ f →
    ∃ i, C^[i] n = oddPart f n ∧ oddPart f n % 2 = 1 := by
  induction f with
  | zero => intro n h1 h2; omega
  | succ f ih =>
    intro n h1 h2
    simp only [oddPart]
    split_ifs with h
    · obtain ⟨i, hi, ho⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨i + 1, ?_, ho⟩
      rw [Function.iterate_succ_apply, show C n = n / 2 by simp [C, h]]
      exact hi
    · exact ⟨0, rfl, by omega⟩

theorem Rstep (x : ℕ) (hx : x % 2 = 1) : ∃ i, 0 < i ∧ C^[i] x = R x ∧ R x % 2 = 1 := by
  obtain ⟨i, hi, ho⟩ := op (3 * x + 1) (3 * x + 1) (by omega) le_rfl
  refine ⟨i + 1, by omega, ?_, ho⟩
  rw [Function.iterate_succ_apply, show C x = 3 * x + 1 by simp [C]; omega]
  exact hi

theorem cyc (l : ℕ) : C^[l] 1 = 1 ∨ C^[l] 1 = 2 ∨ C^[l] 1 = 4 := by
  induction l with
  | zero => left; rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h | h <;> rw [h] <;> simp [C]

theorem forward (j : ℕ) : ∀ x : ℕ, x % 2 = 1 → C^[j] x = 1 → ∃ n, R^[n] x = 1 := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro x hx h
    obtain ⟨i, hi0, hi, hRo⟩ := Rstep x hx
    by_cases hij : i ≤ j
    · have h2 : C^[j - i] (R x) = 1 := by
        rw [← hi, ← Function.iterate_add_apply, Nat.sub_add_cancel hij]; exact h
      obtain ⟨n, hn⟩ := ih (j - i) (by omega) (R x) hRo h2
      exact ⟨n + 1, by rw [Function.iterate_succ_apply]; exact hn⟩
    · have h2 : C^[i - j] 1 = R x := by
        rw [← h, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]; exact hi
      rcases cyc (i - j) with h1 | h1 | h1 <;> rw [h1] at h2
      · exact ⟨1, h2.symm⟩
      · omega
      · omega

theorem backward (n : ℕ) : ∀ x : ℕ, x % 2 = 1 → ∃ j, C^[j] x = R^[n] x := by
  induction n with
  | zero => intro x _; exact ⟨0, rfl⟩
  | succ n ih =>
    intro x hx
    obtain ⟨i, _, hi, hRo⟩ := Rstep x hx
    obtain ⟨j, hj⟩ := ih (R x) hRo
    exact ⟨j + i, by rw [Function.iterate_add_apply, hi, hj, Function.iterate_succ_apply]⟩

end OMA.P_oeis_a372283

open OMA.S_oeis_a372283 OMA.P_oeis_a372283 in
theorem OMA.solution : type_of% @OMA.S_oeis_a372283.main := by
  constructor
  · intro hC k hk
    obtain ⟨j, hj⟩ := hC (2 * k - 1) (by omega)
    obtain ⟨n, hn⟩ := forward j (2 * k - 1) (by omega) hj
    refine ⟨n + 1, by omega, ?_⟩
    show R^[n + 1 - 1] (2 * k - 1) = 1
    rw [Nat.add_sub_cancel]
    exact hn
  · intro hA m hm
    obtain ⟨i, hi, ho⟩ := op m m hm le_rfl
    obtain ⟨n, hn0, hn⟩ := hA ((oddPart m m + 1) / 2) (by omega)
    have hx : 2 * ((oddPart m m + 1) / 2) - 1 = oddPart m m := by omega
    have hn' : R^[n - 1] (oddPart m m) = 1 := by
      have := hn
      unfold A at this
      rwa [hx] at this
    obtain ⟨j, hj⟩ := backward (n - 1) (oddPart m m) ho
    exact ⟨j + i, by rw [Function.iterate_add_apply, hi, hj, hn']⟩
