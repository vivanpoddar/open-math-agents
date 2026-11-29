import OMAStatements.S_oeis_a286179
import Mathlib

open OMA.S_oeis_a286179

namespace OMA.P

lemma x1 : x 1 = 1 := by
  unfold x
  norm_num [Finset.sum_range_succ]

lemma x2 : x 2 = ((35 : ℤ) : ℚ) / ((32 : ℤ) : ℚ) := by
  unfold x
  norm_num [Finset.sum_range_succ, Nat.choose]

lemma n2 : (x 2).num = 35 := by
  rw [x2]
  exact Rat.num_div_eq_of_coprime (a := 35) (b := 32) (by norm_num) (by decide)

lemma d2 : (x 2).den = 32 := by
  rw [x2]
  have h := Rat.den_div_eq_of_coprime (a := 35) (b := 32) (by norm_num) (by decide)
  exact_mod_cast h

lemma s1 : S 1 = 32 / 35 := by
  unfold S A285388 A285389
  rw [Finset.Icc_self, Finset.sum_singleton, show (1 : ℕ) + 1 = 2 from rfl, n2, d2, x1]
  norm_num

end OMA.P

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a286179.main) := by
  intro h
  have h1 := h 1 (le_refl 1)
  have e : ((a 1 : ℚ) / (A286178 1 : ℚ)) = S 1 := by
    unfold a A286178
    exact Rat.num_div_den (S 1)
  rw [e, OMA.P.s1] at h1
  norm_num at h1
