import OMAStatements.S_oeis_a123071
import Mathlib

open OMA.S_oeis_a123071

namespace OMA.P

lemma rec_even (n M : ℕ) (h : n = 2 * M + 8) :
    2 * (a n : ℤ) + (a (n - 1) : ℤ) - 2 * (n : ℤ) * (a (n - 2) : ℤ)
      + (-(n : ℤ) - 10) * (a (n - 3) : ℤ)
      - 2 * ((n : ℤ) - 2) * ((n : ℤ) + 2) * (a (n - 4) : ℤ)
      + (-(n : ℤ) ^ 2 - 2 * (n : ℤ) + 23) * (a (n - 5) : ℤ)
      + 2 * ((n : ℤ) - 5) * ((n : ℤ) ^ 2 - 7 * (n : ℤ) + 11) * (a (n - 6) : ℤ)
      + ((n : ℤ) - 6) * ((n : ℤ) - 5) ^ 2 * (a (n - 7) : ℤ) = 0 := by
  subst h
  have t1 : 2 * M + 8 - 1 = 2 * M + 7 := by omega
  have t2 : 2 * M + 8 - 2 = 2 * M + 6 := by omega
  have t3 : 2 * M + 8 - 3 = 2 * M + 5 := by omega
  have t4 : 2 * M + 8 - 4 = 2 * M + 4 := by omega
  have t5 : 2 * M + 8 - 5 = 2 * M + 3 := by omega
  have t6 : 2 * M + 8 - 6 = 2 * M + 2 := by omega
  have t7 : 2 * M + 8 - 7 = 2 * M + 1 := by omega
  simp only [t1, t2, t3, t4, t5, t6, t7]
  have e0 : a (2 * M + 8) = b (M + 4) * b (M + 4) := by
    unfold a
    rw [show (2 * M + 8) / 2 = M + 4 from by omega, show (2 * M + 8 + 1) / 2 = M + 4 from by omega]
  have e1 : a (2 * M + 7) = b (M + 3) * b (M + 4) := by
    unfold a
    rw [show (2 * M + 7) / 2 = M + 3 from by omega, show (2 * M + 7 + 1) / 2 = M + 4 from by omega]
  have e2 : a (2 * M + 6) = b (M + 3) * b (M + 3) := by
    unfold a
    rw [show (2 * M + 6) / 2 = M + 3 from by omega, show (2 * M + 6 + 1) / 2 = M + 3 from by omega]
  have e3 : a (2 * M + 5) = b (M + 2) * b (M + 3) := by
    unfold a
    rw [show (2 * M + 5) / 2 = M + 2 from by omega, show (2 * M + 5 + 1) / 2 = M + 3 from by omega]
  have e4 : a (2 * M + 4) = b (M + 2) * b (M + 2) := by
    unfold a
    rw [show (2 * M + 4) / 2 = M + 2 from by omega, show (2 * M + 4 + 1) / 2 = M + 2 from by omega]
  have e5 : a (2 * M + 3) = b (M + 1) * b (M + 2) := by
    unfold a
    rw [show (2 * M + 3) / 2 = M + 1 from by omega, show (2 * M + 3 + 1) / 2 = M + 2 from by omega]
  have e6 : a (2 * M + 2) = b (M + 1) * b (M + 1) := by
    unfold a
    rw [show (2 * M + 2) / 2 = M + 1 from by omega, show (2 * M + 2 + 1) / 2 = M + 1 from by omega]
  have e7 : a (2 * M + 1) = b M * b (M + 1) := by
    unfold a
    rw [show (2 * M + 1) / 2 = M from by omega, show (2 * M + 1 + 1) / 2 = M + 1 from by omega]
  have r2 : b (M + 2) = 2 * b (M + 1) + 2 * (M + 1) * b M := rfl
  have r3 : b (M + 3) = 2 * b (M + 2) + 2 * (M + 2) * b (M + 1) := rfl
  have r4 : b (M + 4) = 2 * b (M + 3) + 2 * (M + 3) * b (M + 2) := rfl
  rw [e0, e1, e2, e3, e4, e5, e6, e7, r4, r3, r2]
  push_cast
  ring

lemma rec_odd (n M : ℕ) (h : n = 2 * M + 7) :
    2 * (a n : ℤ) + (a (n - 1) : ℤ) - 2 * (n : ℤ) * (a (n - 2) : ℤ)
      + (-(n : ℤ) - 10) * (a (n - 3) : ℤ)
      - 2 * ((n : ℤ) - 2) * ((n : ℤ) + 2) * (a (n - 4) : ℤ)
      + (-(n : ℤ) ^ 2 - 2 * (n : ℤ) + 23) * (a (n - 5) : ℤ)
      + 2 * ((n : ℤ) - 5) * ((n : ℤ) ^ 2 - 7 * (n : ℤ) + 11) * (a (n - 6) : ℤ)
      + ((n : ℤ) - 6) * ((n : ℤ) - 5) ^ 2 * (a (n - 7) : ℤ) = 0 := by
  subst h
  have t1 : 2 * M + 7 - 1 = 2 * M + 6 := by omega
  have t2 : 2 * M + 7 - 2 = 2 * M + 5 := by omega
  have t3 : 2 * M + 7 - 3 = 2 * M + 4 := by omega
  have t4 : 2 * M + 7 - 4 = 2 * M + 3 := by omega
  have t5 : 2 * M + 7 - 5 = 2 * M + 2 := by omega
  have t6 : 2 * M + 7 - 6 = 2 * M + 1 := by omega
  have t7 : 2 * M + 7 - 7 = 2 * M := by omega
  simp only [t1, t2, t3, t4, t5, t6, t7]
  have e0 : a (2 * M + 7) = b (M + 3) * b (M + 4) := by
    unfold a
    rw [show (2 * M + 7) / 2 = M + 3 from by omega, show (2 * M + 7 + 1) / 2 = M + 4 from by omega]
  have e1 : a (2 * M + 6) = b (M + 3) * b (M + 3) := by
    unfold a
    rw [show (2 * M + 6) / 2 = M + 3 from by omega, show (2 * M + 6 + 1) / 2 = M + 3 from by omega]
  have e2 : a (2 * M + 5) = b (M + 2) * b (M + 3) := by
    unfold a
    rw [show (2 * M + 5) / 2 = M + 2 from by omega, show (2 * M + 5 + 1) / 2 = M + 3 from by omega]
  have e3 : a (2 * M + 4) = b (M + 2) * b (M + 2) := by
    unfold a
    rw [show (2 * M + 4) / 2 = M + 2 from by omega, show (2 * M + 4 + 1) / 2 = M + 2 from by omega]
  have e4 : a (2 * M + 3) = b (M + 1) * b (M + 2) := by
    unfold a
    rw [show (2 * M + 3) / 2 = M + 1 from by omega, show (2 * M + 3 + 1) / 2 = M + 2 from by omega]
  have e5 : a (2 * M + 2) = b (M + 1) * b (M + 1) := by
    unfold a
    rw [show (2 * M + 2) / 2 = M + 1 from by omega, show (2 * M + 2 + 1) / 2 = M + 1 from by omega]
  have e6 : a (2 * M + 1) = b M * b (M + 1) := by
    unfold a
    rw [show (2 * M + 1) / 2 = M from by omega, show (2 * M + 1 + 1) / 2 = M + 1 from by omega]
  have e7 : a (2 * M) = b M * b M := by
    unfold a
    rw [show (2 * M) / 2 = M from by omega, show (2 * M + 1) / 2 = M from by omega]
  have r2 : b (M + 2) = 2 * b (M + 1) + 2 * (M + 1) * b M := rfl
  have r3 : b (M + 3) = 2 * b (M + 2) + 2 * (M + 2) * b (M + 1) := rfl
  have r4 : b (M + 4) = 2 * b (M + 3) + 2 * (M + 3) * b (M + 2) := rfl
  rw [e0, e1, e2, e3, e4, e5, e6, e7, r4, r3, r2]
  push_cast
  ring

end OMA.P

theorem OMA.solution : type_of% @OMA.S_oeis_a123071.main := by
  intro n hn
  rcases Nat.even_or_odd' n with ⟨i, h | h⟩
  · exact OMA.P.rec_even n (i - 4) (by omega)
  · exact OMA.P.rec_odd n (i - 3) (by omega)
