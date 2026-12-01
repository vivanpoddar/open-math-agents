import OMAStatements.S_mo_307210
import Mathlib

namespace MO307210Aux

theorem coprime_sub_one (n : ℕ) (hn : 1 ≤ n) : Nat.Coprime n (n - 1) := by
  have e : n = (n - 1) + 1 := by omega
  have h1 : Nat.Coprime ((n - 1) + 1) (n - 1) := by
    rw [Nat.coprime_comm, Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  rw [e] at h1 ⊢
  simpa using h1

theorem bound (n : ℕ) (hn : 8 ≤ n) : 3 ≤ n.totient := by
  obtain ⟨t, ht1, ht2, htc⟩ : ∃ t, 1 < t ∧ t < n - 1 ∧ Nat.Coprime n t := by
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | hodd
    · rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
      · refine ⟨m + 1, by omega, by omega, ?_⟩
        rw [hm, ← two_mul]
        exact Nat.Coprime.mul (Nat.coprime_two_left.mpr ⟨r, by omega⟩)
          (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right m))
      · refine ⟨m + 2, by omega, by omega, ?_⟩
        rw [hm, ← two_mul]
        exact Nat.Coprime.mul (Nat.coprime_two_left.mpr ⟨r + 1, by omega⟩)
          (Nat.coprime_self_add_right.mpr (Nat.coprime_two_right.mpr ⟨r, hr⟩))
    · exact ⟨2, by omega, by omega, Nat.coprime_two_right.mpr hodd⟩
  rw [Nat.totient_eq_card_coprime]
  have hsub : ({1, t, n - 1} : Finset ℕ) ⊆ (Finset.range n).filter (fun a => Nat.Coprime n a) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_range]
    rcases hx with rfl | rfl | rfl
    · exact ⟨by omega, Nat.coprime_one_right n⟩
    · exact ⟨by omega, htc⟩
    · exact ⟨by omega, coprime_sub_one n (by omega)⟩
  have hcard : ({1, t, n - 1} : Finset ℕ).card = 3 := by
    rw [Finset.card_eq_three]
    exact ⟨1, t, n - 1, by omega, by omega, by omega, rfl⟩
  calc 3 = ({1, t, n - 1} : Finset ℕ).card := hcard.symm
    _ ≤ _ := Finset.card_le_card hsub

end MO307210Aux

theorem OMA.solution : type_of% @OMA.S_mo_307210.main := by
  refine ⟨fun n => ⟨fun h => ?_, ?_⟩, ?_⟩
  · by_cases hn : 8 ≤ n
    · have := MO307210Aux.bound n hn
      omega
    · push_neg at hn
      revert h
      interval_cases n <;> decide
  · rintro (rfl | rfl | rfl) <;> decide
  · intro p q hp hq
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    constructor
    · intro h
      have h' : ((2 * (p + q) : ℕ) : ℚ) = ((p * q : ℕ) : ℚ) := by
        push_cast
        field_simp at h
        linear_combination h
      have h2 : 2 * (p + q) = p * q := by exact_mod_cast h'
      have hp6 : p ≤ 6 := by
        by_contra H
        push_neg at H
        have hq2 : q ≤ 2 := by nlinarith
        interval_cases q <;> omega
      have hq6 : q ≤ 6 := by
        by_contra H
        push_neg at H
        have hp2 : p ≤ 2 := by nlinarith
        interval_cases p <;> omega
      interval_cases p <;> interval_cases q <;> omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
