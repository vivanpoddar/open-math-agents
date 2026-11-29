import OMAStatements.S_oeis_a221703
import Mathlib

open OMA.S_oeis_a221703

namespace OMA.P

/-- central binomial coefficients and the second binomial of the formula, as rationals -/
def cbq (m : ℕ) : ℚ := ((2 * m).choose m : ℚ)
def Bq (n : ℕ) : ℚ := ((2 * n).choose (n - 2) : ℚ)

lemma cb_ratio (m m' : ℕ) (h : m' = m + 1) :
    ((m : ℚ) + 1) * cbq m' = 2 * (2 * (m : ℚ) + 1) * cbq m := by
  subst h
  have h := Nat.succ_mul_centralBinom_succ m
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
  unfold cbq
  exact_mod_cast h

lemma B_rel (n m : ℕ) (h : n = m + 2) :
    Bq n * ((m : ℚ) + 4) * ((m : ℚ) + 3) = cbq n * ((m : ℚ) + 2) * ((m : ℚ) + 1) := by
  subst h
  have h1 := Nat.choose_succ_right_eq (2 * (m + 2)) m
  have h2 := Nat.choose_succ_right_eq (2 * (m + 2)) (m + 1)
  rw [show 2 * (m + 2) - m = m + 4 from by omega] at h1
  rw [show 2 * (m + 2) - (m + 1) = m + 3 from by omega] at h2
  have h1' : ((2 * (m + 2)).choose (m + 1) : ℚ) * ((m : ℚ) + 1)
      = ((2 * (m + 2)).choose m : ℚ) * ((m : ℚ) + 4) := by exact_mod_cast h1
  have h2' : ((2 * (m + 2)).choose (m + 1 + 1) : ℚ) * ((m : ℚ) + 2)
      = ((2 * (m + 2)).choose (m + 1) : ℚ) * ((m : ℚ) + 3) := by exact_mod_cast h2
  unfold Bq cbq
  rw [show m + 2 - 2 = m from by omega]
  linear_combination (-((m : ℚ) + 3)) * h1' - ((m : ℚ) + 1) * h2'

lemma A_form (n m : ℕ) (h : n = m + 1) :
    (n : ℚ) * a n = (n : ℚ) * (3 * (n : ℚ) - 2) * cbq m - 4 * Bq n + (n : ℚ) * 2 ^ (2 * m + 1) := by
  subst h
  unfold a f cbq Bq
  rw [show 2 * (m + 1) - 2 = 2 * m from by omega, show m + 1 - 1 = m from by omega,
    show 2 * (m + 1) - 1 = 2 * m + 1 from by omega]
  have hne : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp
  push_cast
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
lemma rec (N : ℕ) : (((N : ℚ) + 7)*(101496*(N : ℚ) ^ 2 - 8478751*(N : ℚ) + 3038356)) * a (N + 5) + (8*(12687*(N : ℚ) ^ 3 + 14192752*(N : ℚ) ^ 2 + 80425026*(N : ℚ) + 3133835)) * a (N + 4) + (-4*(1420944*(N : ℚ) ^ 3 + 133204960*(N : ℚ) ^ 2 + 602948022*(N : ℚ) + 276270581)) * a (N + 3) + (48*(2*(N : ℚ) + 3)*(152244*(N : ℚ) ^ 2 + 8227644*(N : ℚ) + 18458437)) * a (N + 2) = 0 := by
  have af0 := A_form (N + 5) (N + 4) (by omega)
  have af1 := A_form (N + 4) (N + 3) (by omega)
  have af2 := A_form (N + 3) (N + 2) (by omega)
  have af3 := A_form (N + 2) (N + 1) (by omega)
  have br0 := B_rel (N + 5) (N + 3) (by omega)
  have br1 := B_rel (N + 4) (N + 2) (by omega)
  have br2 := B_rel (N + 3) (N + 1) (by omega)
  have br3 := B_rel (N + 2) (N + 0) (by omega)
  have rc5 := cb_ratio (N + 4) (N + 5) (by omega)
  have rc4 := cb_ratio (N + 3) (N + 4) (by omega)
  have rc3 := cb_ratio (N + 2) (N + 3) (by omega)
  have rc2 := cb_ratio (N + 1) (N + 2) (by omega)
  push_cast at *
  have key : (((N : ℚ) + 2)*((N : ℚ) + 3)*((N : ℚ) + 4)*((N : ℚ) + 5)*((N : ℚ) + 6)) * ((((N : ℚ) + 7)*(101496*(N : ℚ) ^ 2 - 8478751*(N : ℚ) + 3038356)) * a (N + 5) + (8*(12687*(N : ℚ) ^ 3 + 14192752*(N : ℚ) ^ 2 + 80425026*(N : ℚ) + 3133835)) * a (N + 4) + (-4*(1420944*(N : ℚ) ^ 3 + 133204960*(N : ℚ) ^ 2 + 602948022*(N : ℚ) + 276270581)) * a (N + 3) + (48*(2*(N : ℚ) + 3)*(152244*(N : ℚ) ^ 2 + 8227644*(N : ℚ) + 18458437)) * a (N + 2)) = 0 := by
    linear_combination (((N : ℚ) + 2)*((N : ℚ) + 3)*((N : ℚ) + 4)*((N : ℚ) + 6)*((N : ℚ) + 7)*(101496*(N : ℚ) ^ 2 - 8478751*(N : ℚ) + 3038356)) * af0 + (8*((N : ℚ) + 2)*((N : ℚ) + 3)*((N : ℚ) + 5)*((N : ℚ) + 6)*(12687*(N : ℚ) ^ 3 + 14192752*(N : ℚ) ^ 2 + 80425026*(N : ℚ) + 3133835)) * af1 + (-4*((N : ℚ) + 2)*((N : ℚ) + 4)*((N : ℚ) + 5)*((N : ℚ) + 6)*(1420944*(N : ℚ) ^ 3 + 133204960*(N : ℚ) ^ 2 + 602948022*(N : ℚ) + 276270581)) * af2 + (48*((N : ℚ) + 3)*((N : ℚ) + 4)*((N : ℚ) + 5)*((N : ℚ) + 6)*(2*(N : ℚ) + 3)*(152244*(N : ℚ) ^ 2 + 8227644*(N : ℚ) + 18458437)) * af3 + (-4*((N : ℚ) + 2)*((N : ℚ) + 3)*((N : ℚ) + 4)*(101496*(N : ℚ) ^ 2 - 8478751*(N : ℚ) + 3038356)) * br0 + (-32*((N : ℚ) + 2)*((N : ℚ) + 3)*(12687*(N : ℚ) ^ 3 + 14192752*(N : ℚ) ^ 2 + 80425026*(N : ℚ) + 3133835)) * br1 + (16*((N : ℚ) + 2)*((N : ℚ) + 6)*(1420944*(N : ℚ) ^ 3 + 133204960*(N : ℚ) ^ 2 + 602948022*(N : ℚ) + 276270581)) * br2 + (-192*((N : ℚ) + 5)*((N : ℚ) + 6)*(2*(N : ℚ) + 3)*(152244*(N : ℚ) ^ 2 + 8227644*(N : ℚ) + 18458437)) * br3 + (-4*((N : ℚ) + 2)*((N : ℚ) + 3)*((N : ℚ) + 4) ^ 2*(101496*(N : ℚ) ^ 2 - 8478751*(N : ℚ) + 3038356)) * rc5 + (((N : ℚ) + 2)*((N : ℚ) + 3)*((N : ℚ) + 6)*(304488*(N : ℚ) ^ 5 - 20462949*(N : ℚ) ^ 4 - 381883195*(N : ℚ) ^ 3 - 2339243823*(N : ℚ) ^ 2 - 3997560605*(N : ℚ) + 1186469532)) * rc4 + (2*((N : ℚ) + 2)*((N : ℚ) + 5)*((N : ℚ) + 6)*(761220*(N : ℚ) ^ 5 + 129590118*(N : ℚ) ^ 4 + 1529649737*(N : ℚ) ^ 3 + 6554766756*(N : ℚ) ^ 2 + 9884226565*(N : ℚ) + 3046536804)) * rc3 + (-24*((N : ℚ) + 2)*((N : ℚ) + 3)*((N : ℚ) + 4)*((N : ℚ) + 5)*((N : ℚ) + 6)*(3*(N : ℚ) + 4)*(152244*(N : ℚ) ^ 2 + 8227644*(N : ℚ) + 18458437)) * rc2
  exact (mul_eq_zero.mp key).resolve_left (by positivity)

end OMA.P

theorem OMA.solution : type_of% @OMA.S_oeis_a221703.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 5 := ⟨n - 5, by omega⟩
  have t1 : N + 5 - 1 = N + 4 := by omega
  have t2 : N + 5 - 2 = N + 3 := by omega
  have t3 : N + 5 - 3 = N + 2 := by omega
  simp only [t1, t2, t3]
  have h := OMA.P.rec N
  push_cast
  linear_combination h
