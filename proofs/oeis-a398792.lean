import OMAStatements.S_oeis_a398792
import Mathlib

namespace OMA398792Aux

open OMA.S_oeis_a398792

theorem oc_succ (i r : ℕ) : oddCount (i + 1) r =
    oddCount i r + (if (collatz^[i] r) % 2 = 1 then 1 else 0) := by
  unfold oddCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rw [add_zero]

theorem lift (n r : ℕ) : ∀ i, i ≤ n →
    collatz^[i] (r + 2 ^ n) = collatz^[i] r + 3 ^ (oddCount i r) * 2 ^ (n - i) ∧
      oddCount i (r + 2 ^ n) = oddCount i r := by
  intro i
  induction i with
  | zero => intro _; simp [oddCount]
  | succ i ih =>
    intro hi
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨K, hK⟩ : ∃ K, K = 3 ^ oddCount i r * 2 ^ (n - (i + 1)) := ⟨_, rfl⟩
    have hp : 3 ^ oddCount i r * 2 ^ (n - i) = 2 * K := by
      rw [hK, show n - i = n - (i + 1) + 1 by omega, pow_succ]; ring
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', oc_succ, oc_succ, h1, h2, hp]
    generalize collatz^[i] r = x
    have hpar : (x + 2 * K) % 2 = x % 2 := by omega
    rw [hpar]
    unfold collatz
    rw [hpar]
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx
    · rw [if_pos hx, if_pos hx, if_neg (by omega), add_zero, ← hK]
      exact ⟨by omega, rfl⟩
    · rw [if_neg (by omega), if_neg (by omega), if_pos hx]
      have h3 : 3 ^ (oddCount i r + 1) * 2 ^ (n - (i + 1)) = 3 * K := by
        rw [hK, pow_succ]; ring
      rw [h3]
      exact ⟨by omega, rfl⟩

theorem step_ok (n r : ℕ) (hf : collatz^[n] r = collatz^[n] (r + 1))
    (ho : oddCount n r = oddCount n (r + 1)) :
    collatz^[n + 1] r = collatz^[n + 1] (r + 1) ∧ oddCount (n + 1) r = oddCount (n + 1) (r + 1) := by
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', oc_succ, oc_succ, hf, ho]
  exact ⟨rfl, rfl⟩

end OMA398792Aux

open OMA.S_oeis_a398792 OMA398792Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a398792.main := by
  intro n
  classical
  set P : ℕ → ℕ → Prop := fun k r =>
    collatz^[k] r = collatz^[k] (r + 1) ∧ oddCount k r = oddCount k (r + 1) with hP
  set S := (Finset.range (2 ^ n)).filter (fun r => P n r) with hS
  have ha : a n = S.card := rfl
  have ha1 : a (n + 1) = ((Finset.range (2 ^ (n + 1))).filter (fun r => P (n + 1) r)).card := rfl
  have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
  have hsub : S ∪ S.image (· + 2 ^ n) ⊆ (Finset.range (2 ^ (n + 1))).filter (fun r => P (n + 1) r) := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨hr, hp⟩ := Finset.mem_filter.1 hx
      rw [Finset.mem_range] at hr
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), step_ok n x hp.1 hp.2⟩
    · obtain ⟨r, hrS, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨hr, hp⟩ := Finset.mem_filter.1 hrS
      rw [Finset.mem_range] at hr
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩
      obtain ⟨l1, l2⟩ := lift n r n le_rfl
      obtain ⟨m1, m2⟩ := lift n (r + 1) n le_rfl
      rw [show r + 1 + 2 ^ n = r + 2 ^ n + 1 by ring] at m1 m2
      apply step_ok
      · rw [l1, m1, hp.1, hp.2]
      · rw [l2, m2, hp.2]
  have hdisj : Disjoint S (S.image (· + 2 ^ n)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 hx'
    have := Finset.mem_range.1 (Finset.mem_filter.1 hx).1
    omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (add_left_injective (2 ^ n))] at hcard
  rw [ha, ha1]
  omega
