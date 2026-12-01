import OMAStatements.S_mo_268216
import Mathlib

open OMA.S_mo_268216

theorem OMA.solution : type_of% @OMA.S_mo_268216.main := by
  intro r s hr hs
  let G : SimpleGraph (Fin s × Fin r) :=
    { Adj := fun u v => u.1 ≠ v.1
      symm := ⟨fun _ _ h => Ne.symm h⟩
      loopless := ⟨fun _ h => h rfl⟩ }
  let label : Fin s × Fin r ≃ Fin (r * s) := (Equiv.prodComm _ _).trans finProdFinEquiv
  have hl : ∀ u, (label u).val % s = u.1.val := by
    intro u
    show (u.1.val + s * u.2.val) % s = u.1.val
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u.1.2]
  refine ⟨G, label, ?_, ?_, ?_⟩
  · intro u v
    rw [hl, hl]
    show u.1 ≠ v.1 ↔ _
    rw [Ne, Fin.ext_iff]
  · refine ⟨fun u v => if u.1 = v.1 then 1 else 0, ?_, ?_, ?_⟩
    · intro u v
      rcases eq_or_ne u.1 v.1 with h | h
      · simp [h]
      · simp [h, Ne.symm h]
    · intro u v h
      have h' : u.1 = v.1 := not_not.1 h
      simp [h']
    · intro x
      have hin : ∀ u : Fin s × Fin r,
          ∑ v, (if u.1 = v.1 then (1 : ℝ) else 0) * x v = ∑ l, x (u.1, l) := by
        intro u
        rw [Fintype.sum_prod_type, Finset.sum_eq_single u.1]
        · simp
        · intro k _ hk
          simp [Ne.symm hk]
        · simp
      simp_rw [hin]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      show ∑ j, x (i, j) * ∑ l, x (i, l) ≤ _
      rw [← Finset.sum_mul, ← sq]
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin r)))
        (f := fun j => x (i, j))
      simpa using this
  · rintro t ⟨M, -, hM1, hq⟩
    let i0 : Fin s := ⟨0, hs⟩
    have h := hq (fun u => if u.1 = i0 then 1 else 0)
    have hin : ∀ j : Fin r,
        ∑ v : Fin s × Fin r, M (i0, j) v * (if v.1 = i0 then (1 : ℝ) else 0) = r := by
      intro j
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i0]
      · have : ∀ l : Fin r, M (i0, j) (i0, l) = 1 := fun l => hM1 _ _ (fun h => h rfl)
        simp [this]
      · intro k _ hk
        simp [hk]
      · simp
    have hL : (∑ u : Fin s × Fin r, (if u.1 = i0 then (1 : ℝ) else 0) *
        ∑ v, M u v * (if v.1 = i0 then (1 : ℝ) else 0)) = r * r := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i0]
      · have e : ∀ j : Fin r, (if ((i0, j) : Fin s × Fin r).1 = i0 then (1 : ℝ) else 0) *
            ∑ v, M (i0, j) v * (if v.1 = i0 then (1 : ℝ) else 0) = r := fun j => by
          rw [if_pos rfl, one_mul, hin j]
        rw [Finset.sum_congr rfl (fun j _ => e j)]
        simp
      · intro k _ hk
        simp [hk]
      · simp
    have hR : (∑ u : Fin s × Fin r, (if u.1 = i0 then (1 : ℝ) else 0) ^ 2) = r := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i0]
      · simp
      · intro k _ hk
        simp [hk]
      · simp
    rw [hL, hR] at h
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    nlinarith
