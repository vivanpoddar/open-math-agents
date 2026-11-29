import OMAStatements.S_oeis_a060164
import Mathlib

open Function

theorem OMA.solution : type_of% @OMA.S_oeis_a060164.main := by
  intro X f h1 h61
  classical
  have hper : ∀ x, minimalPeriod f x = 3 → IsPeriodicPt f 3 x := by
    intro x hx
    have h := isPeriodicPt_minimalPeriod f x
    rwa [hx] at h
  have hpp : ∀ x, minimalPeriod f x = 3 → x ∈ periodicPts f := fun x hx =>
    mk_mem_periodicPts (by norm_num) (hper x hx)
  have hunion : ptsOfPeriod f 3 = fixedPoints f ∪ {x | minimalPeriod f x = 3} := by
    ext x
    constructor
    · intro hx
      have hd := IsPeriodicPt.minimalPeriod_dvd hx
      rcases (Nat.dvd_prime Nat.prime_three).1 hd with h | h
      · left; exact minimalPeriod_eq_one_iff_isFixedPt.1 h
      · right; exact h
    · rintro (hx | hx)
      · exact IsFixedPt.isPeriodicPt hx 3
      · exact hper x hx
  have hdisj : Disjoint (fixedPoints f) {x | minimalPeriod f x = 3} := by
    rw [Set.disjoint_left]
    intro x hx hxA
    have h : minimalPeriod f x = 1 := minimalPeriod_eq_one_iff_isFixedPt.2 hx
    rw [show minimalPeriod f x = 3 from hxA] at h
    omega
  have hfin : (ptsOfPeriod f 3).Finite := Set.finite_of_ncard_ne_zero (by omega)
  have hAfin : ({x | minimalPeriod f x = 3} : Set X).Finite :=
    hfin.subset (by rw [hunion]; exact Set.subset_union_right)
  have hFfin : (fixedPoints f).Finite :=
    hfin.subset (by rw [hunion]; exact Set.subset_union_left)
  have hA60 : ({x | minimalPeriod f x = 3} : Set X).ncard = 60 := by
    have h := Set.ncard_union_eq hdisj hFfin hAfin
    rw [← hunion, h61, h1] at h
    omega
  have hfib : ∀ x, minimalPeriod f x = 3 →
      (hAfin.toFinset.filter (fun y => periodicOrbit f y = periodicOrbit f x)) =
        {x, f x, f (f x)} := by
    intro x hx
    ext y
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_insert,
      Finset.mem_singleton, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hy, hyx⟩
      have hmem : y ∈ periodicOrbit f y := self_mem_periodicOrbit (hpp y hy)
      rw [hyx, mem_periodicOrbit_iff (hpp x hx)] at hmem
      obtain ⟨n, rfl⟩ := hmem
      rw [← (hper x hx).iterate_mod_apply n]
      have h3 : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
      interval_cases (n % 3)
      · left; rfl
      · right; left; rfl
      · right; right; rfl
    · have key : ∀ k, minimalPeriod f (f^[k] x) = 3 ∧
          periodicOrbit f (f^[k] x) = periodicOrbit f x := fun k =>
        ⟨(minimalPeriod_apply_iterate (hpp x hx) k).trans hx,
          periodicOrbit_apply_iterate_eq (hpp x hx) k⟩
      rintro (rfl | rfl | rfl)
      · exact key 0
      · exact key 1
      · exact key 2
  have hcard : ∀ x, minimalPeriod f x = 3 → ({x, f x, f (f x)} : Finset X).card = 3 := by
    intro x hx
    have hlt : ∀ m n, m < 3 → n < 3 → (f^[m] x = f^[n] x ↔ m = n) := by
      intro m n hm hn
      exact iterate_eq_iterate_iff_of_lt_minimalPeriod (by rw [hx]; exact hm) (by rw [hx]; exact hn)
    have n01 : x ≠ f x := fun h => by
      have := (hlt 0 1 (by norm_num) (by norm_num)).1 h
      omega
    have n02 : x ≠ f (f x) := fun h => by
      have := (hlt 0 2 (by norm_num) (by norm_num)).1 h
      omega
    have n12 : f x ≠ f (f x) := fun h => by
      have := (hlt 1 2 (by norm_num) (by norm_num)).1 h
      omega
    exact Finset.card_eq_three.2 ⟨x, f x, f (f x), n01, n02, n12, rfl⟩
  have himg : (periodicOrbit f '' {x | minimalPeriod f x = 3}).ncard =
      (hAfin.toFinset.image (periodicOrbit f)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    simp
  rw [himg]
  have hsum := Finset.card_eq_sum_card_fiberwise (s := hAfin.toFinset)
    (t := hAfin.toFinset.image (periodicOrbit f)) (f := periodicOrbit f)
    (fun x hx => Finset.mem_image_of_mem _ hx)
  have h60 : hAfin.toFinset.card = 60 := by
    rw [← Set.ncard_eq_toFinset_card _ hAfin]
    exact hA60
  have hall : ∀ b ∈ hAfin.toFinset.image (periodicOrbit f),
      (hAfin.toFinset.filter (fun y => periodicOrbit f y = b)).card = 3 := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
    have hxA : minimalPeriod f x = 3 := by
      have h := (Set.Finite.mem_toFinset hAfin).1 hx
      exact h
    rw [hfib x hxA, hcard x hxA]
  rw [h60, Finset.sum_congr rfl hall, Finset.sum_const, smul_eq_mul] at hsum
  omega
