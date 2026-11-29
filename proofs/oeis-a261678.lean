import OMAStatements.S_oeis_a261678
import Mathlib

open OMA.S_oeis_a261678

namespace OMA.P

lemma par (a : ℕ) (hp : pal a) : a = 0 ∨ a % 2 = 1 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have hne : Nat.digits 2 a ≠ [] := Nat.digits_ne_nil_iff_ne_zero.2 ha
    have hlast : (Nat.digits 2 a).getLast hne ≠ 0 := Nat.getLast_digit_ne_zero 2 ha
    have hrev : (Nat.digits 2 a).reverse = Nat.digits 2 a := List.Palindrome.reverse_eq hp
    have hd : Nat.digits 2 a = (a % 2) :: Nat.digits 2 (a / 2) :=
      Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero ha)
    have hhead : (Nat.digits 2 a).head hne = a % 2 := by
      simp only [hd, List.head_cons]
    have hl : (Nat.digits 2 a).getLast hne = (Nat.digits 2 a).head hne := by
      have h1 := List.head_reverse (l := Nat.digits 2 a) (by rw [hrev]; exact hne)
      simp only [hrev] at h1
      exact h1.symm
    rw [hl, hhead] at hlast
    omega

lemma pal0 : pal 0 := by
  unfold pal
  rw [Nat.digits_zero]
  exact List.Palindrome.nil

lemma pal1 : pal 1 := by
  unfold pal
  rw [show Nat.digits 2 1 = [1] by norm_num]
  exact List.Palindrome.singleton 1

lemma two_three (n : ℕ) (h : two n) : three n := by
  obtain ⟨a, b, ha, hb, e⟩ := h
  exact ⟨a, b, 0, ha, hb, pal0, by omega⟩

lemma even_three_two (n : ℕ) (hn : Even n) (h : three n) : two n := by
  obtain ⟨a, b, c, ha, hb, hc, e⟩ := h
  obtain ⟨k, hk⟩ := hn
  rcases par a ha with rfl | ha'
  · exact ⟨b, c, hb, hc, by omega⟩
  · rcases par b hb with rfl | hb'
    · exact ⟨a, c, ha, hc, by omega⟩
    · rcases par c hc with rfl | hc'
      · exact ⟨a, b, ha, hb, by omega⟩
      · omega

end OMA.P

open OMA.P

theorem OMA.solution : type_of% @OMA.S_oeis_a261678.main := by
  refine ⟨?_, ?_, ?_⟩
  · rintro n ⟨hn, h2⟩ h3
    exact h2 (even_three_two n hn h3)
  · intro hodd
    ext n
    constructor
    · rintro ⟨hn, h2⟩ h3
      exact h2 (even_three_two n hn h3)
    · intro h3
      refine ⟨?_, fun h2 => h3 (two_three n h2)⟩
      by_contra hne
      exact h3 (hodd n (Nat.not_even_iff_odd.1 hne))
  · constructor
    · intro hodd n
      rcases Nat.even_or_odd n with he | ho
      · rcases Nat.eq_zero_or_pos n with rfl | hpos
        · exact ⟨0, 0, 0, 0, pal0, pal0, pal0, pal0, rfl⟩
        · obtain ⟨k, hk⟩ := he
          have ho : Odd (n - 1) := ⟨k - 1, by omega⟩
          obtain ⟨a, b, c, ha, hb, hc, e⟩ := hodd (n - 1) ho
          exact ⟨a, b, c, 1, ha, hb, hc, pal1, by omega⟩
      · obtain ⟨a, b, c, ha, hb, hc, e⟩ := hodd n ho
        exact ⟨a, b, c, 0, ha, hb, hc, pal0, by omega⟩
    · intro h4 n ho
      obtain ⟨a, b, c, d, ha, hb, hc, hd, e⟩ := h4 n
      obtain ⟨k, hk⟩ := ho
      rcases par a ha with rfl | ha'
      · exact ⟨b, c, d, hb, hc, hd, by omega⟩
      · rcases par b hb with rfl | hb'
        · exact ⟨a, c, d, ha, hc, hd, by omega⟩
        · rcases par c hc with rfl | hc'
          · exact ⟨a, b, d, ha, hb, hd, by omega⟩
          · rcases par d hd with rfl | hd'
            · exact ⟨a, b, c, ha, hb, hc, by omega⟩
            · omega
