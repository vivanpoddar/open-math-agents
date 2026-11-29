import OMAStatements.S_oeis_a027302
import Mathlib

open OMA.S_oeis_a027302 Polynomial Finset

namespace OMA.P

lemma T_zero (m : ℕ) : T m 0 = 1 := rfl

lemma T_succ (m k : ℕ) : T m (k + 1) = (m.choose (k + 1) : ℤ) - (m.choose k : ℤ) := rfl

lemma T_symm (m k : ℕ) (hk : k ≤ m + 1) : T m (m + 1 - k) = - T m k := by
  rcases k with _ | k
  · rw [Nat.sub_zero, T_succ, T_zero, Nat.choose_succ_self, Nat.choose_self]
    norm_num
  · obtain ⟨d, hd⟩ : ∃ d, m = k + d := ⟨m - k, by omega⟩
    subst hd
    rw [show k + d + 1 - (k + 1) = d from by omega]
    rcases d with _ | d
    · rw [T_zero, T_succ, Nat.add_zero, Nat.choose_succ_self, Nat.choose_self]
      norm_num
    · rw [T_succ, T_succ]
      have h1 : (k + (d + 1)).choose (d + 1) = (k + (d + 1)).choose k :=
        Nat.choose_symm_of_eq_add (by omega)
      have h2 : (k + (d + 1)).choose d = (k + (d + 1)).choose (k + 1) :=
        Nat.choose_symm_of_eq_add (by omega)
      rw [h1, h2]
      ring

lemma f_symm (m k : ℕ) (hk : k ≤ m) :
    T m (m - k) * T m (m - k + 1) = T m k * T m (k + 1) := by
  have h1 := T_symm m (k + 1) (by omega)
  have h2 := T_symm m k (by omega)
  rw [show m + 1 - (k + 1) = m - k from by omega] at h1
  rw [show m - k + 1 = m + 1 - k from by omega, h1, h2]
  ring

/-- the generating polynomial of row m of the ballot triangle -/
noncomputable def P (m : ℕ) : ℤ[X] := (1 - X) * (1 + X) ^ m

lemma coeffP (m k : ℕ) : (P m).coeff k = T m k := by
  unfold P
  rw [sub_mul, one_mul, coeff_sub]
  rcases k with _ | k
  · rw [coeff_X_mul_zero, coeff_one_add_X_pow, Nat.choose_zero_right, T_zero]
    norm_num
  · rw [coeff_X_mul, coeff_one_add_X_pow, coeff_one_add_X_pow, T_succ]

lemma PP (m : ℕ) : (P m * P m).coeff (m + 2)
    = ((2 * m).choose (m + 2) : ℤ) - ((2 * m).choose (m + 1) + (2 * m).choose (m + 1))
      + (2 * m).choose m := by
  have e : P m * P m = (1 + X) ^ (2 * m) - (X * (1 + X) ^ (2 * m) + X * (1 + X) ^ (2 * m))
      + X ^ 2 * (1 + X) ^ (2 * m) := by
    unfold P
    rw [two_mul m, pow_add]
    ring
  rw [e, coeff_add, coeff_sub, coeff_add, coeff_X_pow_mul, coeff_X_mul, coeff_one_add_X_pow,
    coeff_one_add_X_pow, coeff_one_add_X_pow]

lemma T_big (m : ℕ) : T m (m + 2) = 0 := by
  rw [T_succ, Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
  norm_num

lemma conv (m : ℕ) : (P m * P m).coeff (m + 2)
    = -(∑ k ∈ range (m + 1), T m k * T m (k + 1)) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeffP]
  rw [Finset.sum_range_succ']
  have e : ∀ k ∈ range (m + 2), T m (k + 1) * T m (m + 2 - (k + 1)) = -(T m k * T m (k + 1)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [show m + 2 - (k + 1) = m + 1 - k from by omega, T_symm m k (by omega)]
    ring
  rw [Finset.sum_congr rfl e, Nat.sub_zero, T_big, mul_zero, add_zero, Finset.sum_neg_distrib,
    Finset.sum_range_succ, T_big, mul_zero, add_zero]

/-- central binomial coefficients as integers -/
def cbz (m : ℕ) : ℤ := ((2 * m).choose m : ℤ)

lemma cb_ratio (m m' : ℕ) (h : m' = m + 1) :
    ((m : ℤ) + 1) * cbz m' = 2 * (2 * (m : ℤ) + 1) * cbz m := by
  subst h
  have h := Nat.succ_mul_centralBinom_succ m
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
  unfold cbz
  exact_mod_cast h

lemma F_closed (M : ℕ) : ((M : ℤ) + 2) * ((M : ℤ) + 3)
    * (∑ k ∈ range (M + 1 + 1), T (M + 1) k * T (M + 1) (k + 1)) = 2 * (M : ℤ) * cbz (M + 1) := by
  have h := conv (M + 1)
  rw [PP] at h
  have h1 := Nat.choose_succ_right_eq (2 * (M + 1)) (M + 1)
  have h2 : (2 * (M + 1)).choose (M + 1 + 2) * (M + 1 + 2)
      = (2 * (M + 1)).choose (M + 1 + 1) * (2 * (M + 1) - (M + 1 + 1)) :=
    Nat.choose_succ_right_eq (2 * (M + 1)) (M + 1 + 1)
  rw [show 2 * (M + 1) - (M + 1) = M + 1 from by omega] at h1
  rw [show 2 * (M + 1) - (M + 1 + 1) = M from by omega] at h2
  have h1' : (((2 * (M + 1)).choose (M + 1 + 1) : ℕ) : ℤ) * ((M : ℤ) + 2)
      = ((2 * (M + 1)).choose (M + 1) : ℤ) * ((M : ℤ) + 1) := by
    exact_mod_cast h1
  have h2' : (((2 * (M + 1)).choose (M + 1 + 2) : ℕ) : ℤ) * ((M : ℤ) + 3)
      = ((2 * (M + 1)).choose (M + 1 + 1) : ℤ) * (M : ℤ) := by
    exact_mod_cast h2
  unfold cbz
  linear_combination (((M : ℤ) + 2) * ((M : ℤ) + 3)) * h + (-((M : ℤ) + 2)) * h2'
    + ((M : ℤ) + 6) * h1'

end OMA.P

namespace OMA.P

open OMA.S_oeis_a027302 Polynomial Finset

lemma half_even (j : ℕ) :
    ∑ k ∈ range (2 * j + 1), T (2 * j) k * T (2 * j) (k + 1)
      = 2 * ∑ k ∈ range j, T (2 * j) k * T (2 * j) (k + 1) - T (2 * j) j ^ 2 := by
  rw [show 2 * j + 1 = j + (1 + j) from by ring, Finset.sum_range_add, Finset.sum_range_add,
    Finset.sum_range_one]
  have e : ∀ x ∈ range j, T (2 * j) (j + (1 + x)) * T (2 * j) (j + (1 + x) + 1)
      = T (2 * j) (j - 1 - x) * T (2 * j) (j - 1 - x + 1) := by
    intro x hx
    rw [Finset.mem_range] at hx
    have h := f_symm (2 * j) (j - 1 - x) (by omega)
    rw [show 2 * j - (j - 1 - x) = j + (1 + x) from by omega] at h
    exact h
  have r := Finset.sum_range_reflect (fun k => T (2 * j) k * T (2 * j) (k + 1)) j
  beta_reduce at r
  rw [Finset.sum_congr rfl e, r]
  have hm := T_symm (2 * j) j (by omega)
  rw [show 2 * j + 1 - j = j + 1 from by omega] at hm
  rw [Nat.add_zero, hm]
  ring

lemma half_odd (j : ℕ) :
    ∑ k ∈ range (2 * j + 1 + 1), T (2 * j + 1) k * T (2 * j + 1) (k + 1)
      = 2 * ∑ k ∈ range j, T (2 * j + 1) k * T (2 * j + 1) (k + 1) := by
  rw [show 2 * j + 1 + 1 = j + (2 + j) from by ring, Finset.sum_range_add, Finset.sum_range_add,
    Finset.sum_range_succ, Finset.sum_range_one]
  have e : ∀ x ∈ range j, T (2 * j + 1) (j + (2 + x)) * T (2 * j + 1) (j + (2 + x) + 1)
      = T (2 * j + 1) (j - 1 - x) * T (2 * j + 1) (j - 1 - x + 1) := by
    intro x hx
    rw [Finset.mem_range] at hx
    have h := f_symm (2 * j + 1) (j - 1 - x) (by omega)
    rw [show 2 * j + 1 - (j - 1 - x) = j + (2 + x) from by omega] at h
    exact h
  have r := Finset.sum_range_reflect (fun k => T (2 * j + 1) k * T (2 * j + 1) (k + 1)) j
  beta_reduce at r
  have z : T (2 * j + 1) (j + 1) = 0 := by
    rw [T_succ, Nat.choose_symm_half]
    ring
  rw [Finset.sum_congr rfl e, r, Nat.add_zero, z]
  ring

lemma t_cb (J : ℕ) : ((J : ℤ) + 2) * T (2 * (J + 1)) (J + 1) = cbz (J + 1) := by
  rw [T_succ]
  have h := Nat.choose_succ_right_eq (2 * (J + 1)) J
  rw [show 2 * (J + 1) - J = J + 2 from by omega] at h
  have h' : ((2 * (J + 1)).choose (J + 1) : ℤ) * ((J : ℤ) + 1)
      = ((2 * (J + 1)).choose J : ℤ) * ((J : ℤ) + 2) := by
    exact_mod_cast h
  unfold cbz
  linear_combination h'

lemma CFe (n m j : ℕ) (hm : m = n + 1) (hmj : m = 2 * j) (hj : 1 ≤ j) :
    2 * ((m : ℤ) + 1) * ((m : ℤ) + 2) * ((j : ℤ) + 1) ^ 2 * a n
      = 2 * ((m : ℤ) - 1) * ((j : ℤ) + 1) ^ 2 * cbz m
        + ((m : ℤ) + 1) * ((m : ℤ) + 2) * cbz j ^ 2 := by
  obtain ⟨J, rfl⟩ : ∃ J, j = J + 1 := ⟨j - 1, by omega⟩
  subst hmj
  have hn : n = 2 * J + 1 := by omega
  subst hn
  have ha : a (2 * J + 1)
      = ∑ k ∈ range (J + 1), T (2 * (J + 1)) k * T (2 * (J + 1)) (k + 1) := by
    unfold a
    rw [show (2 * J + 1 - 1) / 2 + 1 = J + 1 from by omega,
      show 2 * J + 1 + 1 = 2 * (J + 1) from by ring]
  have hF := F_closed (2 * J + 1)
  have hh := half_even (J + 1)
  have ht := t_cb J
  rw [show 2 * J + 1 + 1 = 2 * (J + 1) from by ring] at hF
  rw [hh, ← ha] at hF
  push_cast at hF ⊢
  linear_combination ((J : ℤ) + 2) ^ 2 * hF
    + (2 * ((J : ℤ) + 1) + 1) * (2 * ((J : ℤ) + 1) + 2)
      * (((J : ℤ) + 2) * T (2 * (J + 1)) (J + 1) + cbz (J + 1)) * ht

lemma CFo (n m j : ℕ) (hm : m = n + 1) (hmj : m = 2 * j + 1) (hj : 1 ≤ j) :
    2 * ((m : ℤ) + 1) * ((m : ℤ) + 2) * a n = 2 * ((m : ℤ) - 1) * cbz m := by
  subst hmj
  have hn : n = 2 * j := by omega
  subst hn
  have ha : a (2 * j) = ∑ k ∈ range j, T (2 * j + 1) k * T (2 * j + 1) (k + 1) := by
    unfold a
    rw [show (2 * j - 1) / 2 + 1 = j from by omega]
  have hF := F_closed (2 * j)
  have hh := half_odd j
  rw [hh, ← ha] at hF
  push_cast at hF ⊢
  linear_combination hF

end OMA.P

namespace OMA.P

open OMA.S_oeis_a027302

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
lemma rec_odd (n I : ℕ) (h : n = 2 * I + 5) :
      -((n : ℤ) + 2) * (13 * n - 2) * (3 + n) ^ 2 * a n
        + 10 * (8 * (n : ℤ) ^ 2 + 3 * n - 8) * (n + 2) ^ 2 * a (n - 1)
        + 8 * (12 * (n : ℤ) ^ 4 + 47 * n ^ 3 + 52 * n ^ 2 + 67 * n + 20) * a (n - 2)
        - 160 * (8 * (n : ℤ) ^ 2 + 3 * n - 8) * (n - 1) ^ 2 * a (n - 3)
        + 128 * (7 * (n : ℤ) + 4) * (2 * n - 5) * (-2 + n) ^ 2 * a (n - 4) = 0 := by
  subst h
  have t1 : 2 * I + 5 - 1 = 2 * I + 4 := by omega
  have t2 : 2 * I + 5 - 2 = 2 * I + 3 := by omega
  have t3 : 2 * I + 5 - 3 = 2 * I + 2 := by omega
  have t4 : 2 * I + 5 - 4 = 2 * I + 1 := by omega
  simp only [t1, t2, t3, t4]
  have cf0 := CFe (2 * I + 5) (2 * I + 6) (I + 3) (by omega) (by omega) (by omega)
  have cf1 := CFo (2 * I + 4) (2 * I + 5) (I + 2) (by omega) (by omega) (by omega)
  have cf2 := CFe (2 * I + 3) (2 * I + 4) (I + 2) (by omega) (by omega) (by omega)
  have cf3 := CFo (2 * I + 2) (2 * I + 3) (I + 1) (by omega) (by omega) (by omega)
  have cf4 := CFe (2 * I + 1) (2 * I + 2) (I + 1) (by omega) (by omega) (by omega)
  have rb0 := cb_ratio (2 * I + 5) (2 * I + 6) (by omega)
  have rb1 := cb_ratio (2 * I + 4) (2 * I + 5) (by omega)
  have rb2 := cb_ratio (2 * I + 3) (2 * I + 4) (by omega)
  have rb3 := cb_ratio (2 * I + 2) (2 * I + 3) (by omega)
  have ru0 := cb_ratio (I + 2) (I + 3) (by omega)
  have ru1 := cb_ratio (I + 1) (I + 2) (by omega)
  push_cast at *
  have key : (2*((I : ℤ) + 2) ^ 3*((I : ℤ) + 3) ^ 3*((I : ℤ) + 4)*(2*(I : ℤ) + 5)) * ((-4*((I : ℤ) + 4) ^ 2*(2*(I : ℤ) + 7)*(26*(I : ℤ) + 63)) * a (2 * I + 5) + (10*(2*(I : ℤ) + 7) ^ 2*(32*(I : ℤ) ^ 2 + 166*(I : ℤ) + 207)) * a (2 * I + 4) + (16*(96*(I : ℤ) ^ 4 + 1148*(I : ℤ) ^ 3 + 5114*(I : ℤ) ^ 2 + 10112*(I : ℤ) + 7515)) * a (2 * I + 3) + (-640*((I : ℤ) + 2) ^ 2*(32*(I : ℤ) ^ 2 + 166*(I : ℤ) + 207)) * a (2 * I + 2) + (128*(2*(I : ℤ) + 3) ^ 2*(4*(I : ℤ) + 5)*(14*(I : ℤ) + 39)) * a (2 * I + 1)) = 0 := by
    linear_combination (-2*((I : ℤ) + 2) ^ 3*((I : ℤ) + 3) ^ 3*(2*(I : ℤ) + 5)*(26*(I : ℤ) + 63)) * cf0 + (5*((I : ℤ) + 2) ^ 3*((I : ℤ) + 3) ^ 2*((I : ℤ) + 4)*(2*(I : ℤ) + 5)*(2*(I : ℤ) + 7)*(32*(I : ℤ) ^ 2 + 166*(I : ℤ) + 207)) * cf1 + (8*((I : ℤ) + 2) ^ 3*((I : ℤ) + 4)*(96*(I : ℤ) ^ 4 + 1148*(I : ℤ) ^ 3 + 5114*(I : ℤ) ^ 2 + 10112*(I : ℤ) + 7515)) * cf2 + (-320*((I : ℤ) + 2) ^ 4*((I : ℤ) + 3) ^ 3*((I : ℤ) + 4)*(32*(I : ℤ) ^ 2 + 166*(I : ℤ) + 207)) * cf3 + (64*((I : ℤ) + 3) ^ 3*((I : ℤ) + 4)*(2*(I : ℤ) + 3)*(2*(I : ℤ) + 5)*(4*(I : ℤ) + 5)*(14*(I : ℤ) + 39)) * cf4 + (-2*((I : ℤ) + 2) ^ 3*((I : ℤ) + 3) ^ 2*((I : ℤ) + 4) ^ 2*(2*(I : ℤ) + 5) ^ 2*(26*(I : ℤ) + 63)) * rb0 + (8*((I : ℤ) + 2) ^ 3*((I : ℤ) + 3) ^ 2*((I : ℤ) + 4)*(56*(I : ℤ) ^ 4 + 496*(I : ℤ) ^ 3 + 1490*(I : ℤ) ^ 2 + 1618*(I : ℤ) + 315)) * rb1 + (32*((I : ℤ) + 2) ^ 2*((I : ℤ) + 3) ^ 3*((I : ℤ) + 4)*(104*(I : ℤ) ^ 4 + 956*(I : ℤ) ^ 3 + 3156*(I : ℤ) ^ 2 + 4394*(I : ℤ) + 2115)) * rb2 + (-64*((I : ℤ) + 2) ^ 2*((I : ℤ) + 3) ^ 3*((I : ℤ) + 4)*(2*(I : ℤ) + 1)*(2*(I : ℤ) + 3)*(2*(I : ℤ) + 5)*(14*(I : ℤ) + 39)) * rb3 + (-4*((I : ℤ) + 2) ^ 3*((I : ℤ) + 3)*((I : ℤ) + 4)*(2*(I : ℤ) + 5)*(2*(I : ℤ) + 7)*(26*(I : ℤ) + 63)*(4*(I : ℤ)*cbz (I + 2) + (I : ℤ)*cbz (I + 3) + 10*cbz (I + 2) + 3*cbz (I + 3))) * ru0 + (-32*((I : ℤ) + 2)*((I : ℤ) + 3) ^ 3*((I : ℤ) + 4)*(2*(I : ℤ) + 5)*(4*(I : ℤ) + 5)*(14*(I : ℤ) + 39)*(4*(I : ℤ)*cbz (I + 1) + (I : ℤ)*cbz (I + 2) + 6*cbz (I + 1) + 2*cbz (I + 2))) * ru1
  have g := (mul_eq_zero.mp key).resolve_left (by positivity)
  linear_combination g

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
lemma rec_even (n I : ℕ) (h : n = 2 * I + 6) :
      -((n : ℤ) + 2) * (13 * n - 2) * (3 + n) ^ 2 * a n
        + 10 * (8 * (n : ℤ) ^ 2 + 3 * n - 8) * (n + 2) ^ 2 * a (n - 1)
        + 8 * (12 * (n : ℤ) ^ 4 + 47 * n ^ 3 + 52 * n ^ 2 + 67 * n + 20) * a (n - 2)
        - 160 * (8 * (n : ℤ) ^ 2 + 3 * n - 8) * (n - 1) ^ 2 * a (n - 3)
        + 128 * (7 * (n : ℤ) + 4) * (2 * n - 5) * (-2 + n) ^ 2 * a (n - 4) = 0 := by
  subst h
  have t1 : 2 * I + 6 - 1 = 2 * I + 5 := by omega
  have t2 : 2 * I + 6 - 2 = 2 * I + 4 := by omega
  have t3 : 2 * I + 6 - 3 = 2 * I + 3 := by omega
  have t4 : 2 * I + 6 - 4 = 2 * I + 2 := by omega
  simp only [t1, t2, t3, t4]
  have cf0 := CFo (2 * I + 6) (2 * I + 7) (I + 3) (by omega) (by omega) (by omega)
  have cf1 := CFe (2 * I + 5) (2 * I + 6) (I + 3) (by omega) (by omega) (by omega)
  have cf2 := CFo (2 * I + 4) (2 * I + 5) (I + 2) (by omega) (by omega) (by omega)
  have cf3 := CFe (2 * I + 3) (2 * I + 4) (I + 2) (by omega) (by omega) (by omega)
  have cf4 := CFo (2 * I + 2) (2 * I + 3) (I + 1) (by omega) (by omega) (by omega)
  have rb0 := cb_ratio (2 * I + 6) (2 * I + 7) (by omega)
  have rb1 := cb_ratio (2 * I + 5) (2 * I + 6) (by omega)
  have rb2 := cb_ratio (2 * I + 4) (2 * I + 5) (by omega)
  have rb3 := cb_ratio (2 * I + 3) (2 * I + 4) (by omega)
  have ru0 := cb_ratio (I + 2) (I + 3) (by omega)
  push_cast at *
  have key : (((I : ℤ) + 3) ^ 3*((I : ℤ) + 4)*(2*(I : ℤ) + 5)*(2*(I : ℤ) + 7)) * ((-4*((I : ℤ) + 4)*(2*(I : ℤ) + 9) ^ 2*(13*(I : ℤ) + 38)) * a (2 * I + 6) + (80*((I : ℤ) + 4) ^ 2*(16*(I : ℤ) ^ 2 + 99*(I : ℤ) + 149)) * a (2 * I + 5) + (16*(96*(I : ℤ) ^ 4 + 1340*(I : ℤ) ^ 3 + 6980*(I : ℤ) ^ 2 + 16135*(I : ℤ) + 13999)) * a (2 * I + 4) + (-320*(2*(I : ℤ) + 5) ^ 2*(16*(I : ℤ) ^ 2 + 99*(I : ℤ) + 149)) * a (2 * I + 3) + (1024*((I : ℤ) + 2) ^ 2*(4*(I : ℤ) + 7)*(7*(I : ℤ) + 23)) * a (2 * I + 2)) = 0 := by
    linear_combination (-((I : ℤ) + 3) ^ 3*((I : ℤ) + 4)*(2*(I : ℤ) + 5)*(2*(I : ℤ) + 7)*(2*(I : ℤ) + 9)*(13*(I : ℤ) + 38)) * cf0 + (20*((I : ℤ) + 3) ^ 3*(2*(I : ℤ) + 5)*(16*(I : ℤ) ^ 2 + 99*(I : ℤ) + 149)) * cf1 + (4*((I : ℤ) + 3) ^ 2*((I : ℤ) + 4)*(2*(I : ℤ) + 5)*(96*(I : ℤ) ^ 4 + 1340*(I : ℤ) ^ 3 + 6980*(I : ℤ) ^ 2 + 16135*(I : ℤ) + 13999)) * cf2 + (-80*((I : ℤ) + 4)*(2*(I : ℤ) + 5) ^ 2*(2*(I : ℤ) + 7)*(16*(I : ℤ) ^ 2 + 99*(I : ℤ) + 149)) * cf3 + (256*((I : ℤ) + 2)*((I : ℤ) + 3) ^ 3*((I : ℤ) + 4)*(2*(I : ℤ) + 7)*(4*(I : ℤ) + 7)*(7*(I : ℤ) + 23)) * cf4 + (-4*((I : ℤ) + 3) ^ 4*((I : ℤ) + 4)*(2*(I : ℤ) + 5)*(2*(I : ℤ) + 9)*(13*(I : ℤ) + 38)) * rb0 + (8*((I : ℤ) + 3) ^ 2*((I : ℤ) + 4)*(2*(I : ℤ) + 5)*(28*(I : ℤ) ^ 4 + 304*(I : ℤ) ^ 3 + 1159*(I : ℤ) ^ 2 + 1754*(I : ℤ) + 781)) * rb1 + (16*((I : ℤ) + 3) ^ 2*((I : ℤ) + 4)*(2*(I : ℤ) + 7)*(104*(I : ℤ) ^ 4 + 1164*(I : ℤ) ^ 3 + 4746*(I : ℤ) ^ 2 + 8319*(I : ℤ) + 5227)) * rb2 + (-512*((I : ℤ) + 1)*((I : ℤ) + 2)*((I : ℤ) + 3) ^ 3*((I : ℤ) + 4)*(2*(I : ℤ) + 7)*(7*(I : ℤ) + 23)) * rb3 + (40*((I : ℤ) + 3)*((I : ℤ) + 4)*(2*(I : ℤ) + 5)*(2*(I : ℤ) + 7)*(16*(I : ℤ) ^ 2 + 99*(I : ℤ) + 149)*(4*(I : ℤ)*cbz (I + 2) + (I : ℤ)*cbz (I + 3) + 10*cbz (I + 2) + 3*cbz (I + 3))) * ru0
  have g := (mul_eq_zero.mp key).resolve_left (by positivity)
  linear_combination g

end OMA.P

theorem OMA.solution : type_of% @OMA.S_oeis_a027302.main := by
  intro n hn
  rcases Nat.even_or_odd' n with ⟨i, h | h⟩
  · exact OMA.P.rec_even n (i - 3) (by omega)
  · exact OMA.P.rec_odd n (i - 2) (by omega)
