import OMAStatements.S_oeis_a211439
import Mathlib

namespace OMA.P211439

open OMA.S_oeis_a211439

/-- The set of solutions. -/
noncomputable def T (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter
    (fun t => t.1 + 3 * t.2.1 + 3 * t.2.2 = 0)

lemma a_eq (n : ℕ) : a n = (T n).card := rfl

lemma fiber (n : ℕ) (s : ℤ) (h1 : -(n : ℤ) ≤ 3 * s) (h2 : 3 * s ≤ n) :
    (((T n).filter (fun t => t.2.1 + t.2.2 = s)).card : ℤ) = 2 * (n : ℤ) + 1 - |s| := by
  rcases le_total 0 s with hs | hs
  · have himg : (T n).filter (fun t => t.2.1 + t.2.2 = s)
        = (Finset.Icc (s - (n : ℤ)) n).image (fun x => (-3 * s, x, s - x)) := by
      ext ⟨w, x, y⟩
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨hw, hx, hy⟩, he⟩, hsum⟩
        exact ⟨x, ⟨by omega, by omega⟩, by omega, rfl, by omega⟩
      · rintro ⟨x', ⟨hx1, hx2⟩, hw, hx, hy⟩
        subst hx
        refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, by omega⟩
    rw [himg, Finset.card_image_of_injective _ (fun x y hxy => (Prod.mk.inj (Prod.mk.inj hxy).2).1),
      Int.card_Icc, abs_of_nonneg hs]
    omega
  · have himg : (T n).filter (fun t => t.2.1 + t.2.2 = s)
        = (Finset.Icc (-(n : ℤ)) (s + n)).image (fun x => (-3 * s, x, s - x)) := by
      ext ⟨w, x, y⟩
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨hw, hx, hy⟩, he⟩, hsum⟩
        exact ⟨x, ⟨by omega, by omega⟩, by omega, rfl, by omega⟩
      · rintro ⟨x', ⟨hx1, hx2⟩, hw, hx, hy⟩
        subst hx
        refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, by omega⟩
    rw [himg, Finset.card_image_of_injective _ (fun x y hxy => (Prod.mk.inj (Prod.mk.inj hxy).2).1),
      Int.card_Icc, abs_of_nonpos hs]
    omega

lemma sum_abs (h : ℕ) (N : ℤ) :
    ∑ s ∈ Finset.Icc (-(h : ℤ)) h, (N - |s|) = (2 * (h : ℤ) + 1) * N - h * (h + 1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have e : Finset.Icc (-((h + 1 : ℕ) : ℤ)) ((h + 1 : ℕ) : ℤ)
        = insert (-((h : ℤ) + 1)) (insert ((h : ℤ) + 1) (Finset.Icc (-(h : ℤ)) h)) := by
      ext z
      simp only [Finset.mem_Icc, Finset.mem_insert]
      push_cast
      omega
    have n1 : ((h : ℤ) + 1) ∉ Finset.Icc (-(h : ℤ)) h := by
      simp only [Finset.mem_Icc]
      omega
    have n2 : (-((h : ℤ) + 1)) ∉ insert ((h : ℤ) + 1) (Finset.Icc (-(h : ℤ)) h) := by
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [e, Finset.sum_insert n2, Finset.sum_insert n1, ih, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℤ) ≤ (h : ℤ) + 1)]
    push_cast
    ring

lemma closed (n : ℕ) :
    (a n : ℤ) = (2 * ((n / 3 : ℕ) : ℤ) + 1) * (2 * (n : ℤ) + 1) - ((n / 3 : ℕ) : ℤ) * (((n / 3 : ℕ) : ℤ) + 1) := by
  obtain ⟨h, hh⟩ : ∃ h, n / 3 = h := ⟨_, rfl⟩
  rw [hh, a_eq]
  have hmap : ∀ t ∈ T n, t.2.1 + t.2.2 ∈ Finset.Icc (-(h : ℤ)) (h : ℤ) := by
    rintro ⟨w, x, y⟩ ht
    simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht
    simp only [Finset.mem_Icc]
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  push_cast
  rw [← sum_abs]
  apply Finset.sum_congr rfl
  intro s hs
  simp only [Finset.mem_Icc] at hs
  exact fiber n s (by omega) (by omega)

lemma val0 (q : ℕ) : (a (3 * q + 0) : ℤ) = 11 * (q : ℤ) ^ 2 + 7 * (q : ℤ) + 1 := by
  rw [closed]
  have e : (3 * q + 0) / 3 = q := by omega
  rw [e]
  push_cast
  ring

lemma val1 (q : ℕ) : (a (3 * q + 1) : ℤ) = 11 * (q : ℤ) ^ 2 + 11 * (q : ℤ) + 3 := by
  rw [closed]
  have e : (3 * q + 1) / 3 = q := by omega
  rw [e]
  push_cast
  ring

lemma val2 (q : ℕ) : (a (3 * q + 2) : ℤ) = 11 * (q : ℤ) ^ 2 + 15 * (q : ℤ) + 5 := by
  rw [closed]
  have e : (3 * q + 2) / 3 = q := by omega
  rw [e]
  push_cast
  ring

lemma va0 : a 0 = 1 := by
  have h := val0 0
  norm_num at h
  exact_mod_cast h

lemma va1 : a 1 = 3 := by
  have h := val1 0
  norm_num at h
  exact_mod_cast h

lemma va2 : a 2 = 5 := by
  have h := val2 0
  norm_num at h
  exact_mod_cast h

lemma va3 : a 3 = 19 := by
  have h := val0 1
  norm_num at h
  exact_mod_cast h

lemma va4 : a 4 = 25 := by
  have h := val1 1
  norm_num at h
  exact_mod_cast h

lemma va5 : a 5 = 31 := by
  have h := val2 1
  norm_num at h
  exact_mod_cast h

lemma va6 : a 6 = 59 := by
  have h := val0 2
  norm_num at h
  exact_mod_cast h

lemma rec (n : ℕ) (hn : 7 ≤ n) : (a n : ℤ) = (a (n - 1) : ℤ) + 2 * (a (n - 3) : ℤ) - 2 * (a (n - 4) : ℤ) - (a (n - 6) : ℤ) + (a (n - 7) : ℤ) := by
  obtain ⟨q, s, hs, hq⟩ : ∃ q s, s < 3 ∧ n = 3 * q + s + 7 :=
    ⟨(n - 7) / 3, (n - 7) % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases s
  · have e0 : n = 3 * (q + 2) + 1 := by omega
    have e1 : n - 1 = 3 * (q + 2) + 0 := by omega
    have e3 : n - 3 = 3 * (q + 1) + 1 := by omega
    have e4 : n - 4 = 3 * (q + 1) + 0 := by omega
    have e6 : n - 6 = 3 * q + 1 := by omega
    have e7 : n - 7 = 3 * q + 0 := by omega
    rw [e1, e3, e4, e6, e7, e0]
    rw [val1 (q + 2), val0 (q + 2), val1 (q + 1), val0 (q + 1), val1 q, val0 q]
    push_cast
    ring
  · have e0 : n = 3 * (q + 2) + 2 := by omega
    have e1 : n - 1 = 3 * (q + 2) + 1 := by omega
    have e3 : n - 3 = 3 * (q + 1) + 2 := by omega
    have e4 : n - 4 = 3 * (q + 1) + 1 := by omega
    have e6 : n - 6 = 3 * q + 2 := by omega
    have e7 : n - 7 = 3 * q + 1 := by omega
    rw [e1, e3, e4, e6, e7, e0]
    rw [val2 (q + 2), val1 (q + 2), val2 (q + 1), val1 (q + 1), val2 q, val1 q]
    push_cast
    ring
  · have e0 : n = 3 * (q + 3) + 0 := by omega
    have e1 : n - 1 = 3 * (q + 2) + 2 := by omega
    have e3 : n - 3 = 3 * (q + 2) + 0 := by omega
    have e4 : n - 4 = 3 * (q + 1) + 2 := by omega
    have e6 : n - 6 = 3 * (q + 1) + 0 := by omega
    have e7 : n - 7 = 3 * q + 2 := by omega
    rw [e1, e3, e4, e6, e7, e0]
    rw [val0 (q + 3), val2 (q + 2), val0 (q + 2), val2 (q + 1), val0 (q + 1), val2 q]
    push_cast
    ring

end OMA.P211439

theorem OMA.solution : type_of% @OMA.S_oeis_a211439.main := by
  refine ⟨?_, fun n hn => OMA.P211439.rec n (by omega)⟩
  have key : (PowerSeries.C (1 : ℤ) * PowerSeries.mk (fun n => (OMA.S_oeis_a211439.a n : ℤ)))
      - (PowerSeries.C (1 : ℤ) * (PowerSeries.mk (fun n => (OMA.S_oeis_a211439.a n : ℤ)) * PowerSeries.X ^ 1))
      - (PowerSeries.C (2 : ℤ) * (PowerSeries.mk (fun n => (OMA.S_oeis_a211439.a n : ℤ)) * PowerSeries.X ^ 3))
      + (PowerSeries.C (2 : ℤ) * (PowerSeries.mk (fun n => (OMA.S_oeis_a211439.a n : ℤ)) * PowerSeries.X ^ 4))
      + (PowerSeries.C (1 : ℤ) * (PowerSeries.mk (fun n => (OMA.S_oeis_a211439.a n : ℤ)) * PowerSeries.X ^ 6))
      - (PowerSeries.C (1 : ℤ) * (PowerSeries.mk (fun n => (OMA.S_oeis_a211439.a n : ℤ)) * PowerSeries.X ^ 7))
      - ((PowerSeries.C (1 : ℤ))
      + (PowerSeries.X ^ 1 * PowerSeries.C (2 : ℤ))
      + (PowerSeries.X ^ 2 * PowerSeries.C (2 : ℤ))
      + (PowerSeries.X ^ 3 * PowerSeries.C (12 : ℤ))
      + (PowerSeries.X ^ 4 * PowerSeries.C (2 : ℤ))
      + (PowerSeries.X ^ 5 * PowerSeries.C (2 : ℤ))
      + (PowerSeries.X ^ 6 * PowerSeries.C (1 : ℤ))) = 0 := by
    ext n
    simp only [map_add, map_sub, map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
      PowerSeries.coeff_mk, PowerSeries.coeff_mul_C, PowerSeries.coeff_X_pow, PowerSeries.coeff_X,
      PowerSeries.coeff_C, map_zero]
    rcases Nat.lt_or_ge n 7 with hlt | hge
    · interval_cases n <;> norm_num [OMA.P211439.va0, OMA.P211439.va1, OMA.P211439.va2, OMA.P211439.va3, OMA.P211439.va4, OMA.P211439.va5, OMA.P211439.va6]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
      have h := OMA.P211439.rec (m + 7) (by omega)
      have z0 : ¬ (m + 7 = 0) := by omega
      have z1 : ¬ (m + 7 = 1) := by omega
      have z2 : ¬ (m + 7 = 2) := by omega
      have z3 : ¬ (m + 7 = 3) := by omega
      have z4 : ¬ (m + 7 = 4) := by omega
      have z5 : ¬ (m + 7 = 5) := by omega
      have z6 : ¬ (m + 7 = 6) := by omega
      have w1 : 1 ≤ m + 7 := by omega
      have w3 : 3 ≤ m + 7 := by omega
      have w4 : 4 ≤ m + 7 := by omega
      have w6 : 6 ≤ m + 7 := by omega
      have w7 : 7 ≤ m + 7 := by omega
      simp only [z0, z1, z2, z3, z4, z5, z6, w1, w3, w4, w6, w7, if_true, if_false, zero_mul, mul_zero, add_zero, sub_zero]
      linear_combination (1) * h
  simp only [map_ofNat, map_one] at key
  linear_combination key
