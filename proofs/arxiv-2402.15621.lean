import OMAStatements.S_arxiv_2402_15621
import Mathlib

open OMA.S_arxiv_2402_15621 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15621.main := by
  intro E V K _ _ _ k c x e u w hne hoth v
  classical
  simp only [contracted]
  rw [← Finset.sum_sub_distrib]
  have hg : ∀ z : Fin k → V, cutDistance (K := K) c u v z * ∏ i, x (z i) -
      cutDistance (K := K) c w v z * ∏ i, x (z i) =
      (if c e u = c e v then -1 else 1) * ∏ i, (if c e (z i) = c e v then x (z i) else 0) := by
    intro z
    rw [← sub_mul]
    have hd : cutDistance (K := K) c u v z - cutDistance (K := K) c w v z =
        (if c e u = c e v then -1 else 1) * (if ∀ i, c e (z i) = c e v then 1 else 0) := by
      unfold cutDistance
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single e]
      · by_cases hA : ∀ i, c e (z i) = c e v
        · simp only [hA, and_true, if_true, mul_one]
          clear hA
          cases hu : c e u <;> cases hw : c e w <;> cases hv : c e v <;> simp_all
        · simp only [hA, and_false, if_false, mul_zero, sub_self]
      · intro f _ hf
        rw [hoth f hf]
        simp
      · simp
    rw [hd, Finset.prod_ite_zero]
    simp only [Finset.mem_univ, true_imp_iff]
    split_ifs <;> simp_all
  rw [Finset.sum_congr rfl (fun z _ => hg z), ← Finset.mul_sum, Fintype.sum_pow]
