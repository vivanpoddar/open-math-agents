import OMAStatements.S_mo_496439
import Mathlib

open NumberField

theorem OMA.solution : type_of% @OMA.S_mo_496439.main := by
  intro K _ _ hK p hp q hq hlo hram hdvd
  have hp2 := hp.two_le
  have hne : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  have hP0prime : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).2 (Nat.prime_iff_prime_int.1 hp)
  have : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal := hP0prime.isMaximal hne
  haveI : Fintype ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K)) :=
    (IsDedekindDomain.primesOver_finite _ _).fintype
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)} : Ideal ℤ) (𝓞 K)
  rw [NumberField.RingOfIntegers.rank, hK] at hsum
  have hmem : q ∈ (Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K) := ⟨hq, hlo⟩
  have hle : q.ramificationIdx ℤ * q.inertiaDeg ℤ ≤ 4 := by
    rw [← hsum]
    exact Finset.single_le_sum
      (f := fun q' : (Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K) =>
        q'.1.ramificationIdx ℤ * q'.1.inertiaDeg ℤ)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨q, hmem⟩)
  have hf : 0 < q.inertiaDeg ℤ := Ideal.inertiaDeg_pos q ℤ
  have he4 : q.ramificationIdx ℤ ≤ 4 := le_trans (Nat.le_mul_of_pos_right _ hf) hle
  have hp4 : p ≤ 4 := le_trans (Nat.le_of_dvd (by omega) hdvd) he4
  rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4) with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd hp (by rw [h]; norm_num)
