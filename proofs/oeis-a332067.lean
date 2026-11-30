import OMAStatements.S_oeis_a332067
import Mathlib

open OMA.S_oeis_a332067 in
theorem OMA.solution : type_of% @OMA.S_oeis_a332067.main := by
  intro moves filled cell t d hpos hinj hused hdisj hstep hcell hroom
  have hmono : ∀ k, filled t ⊆ filled (t + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [← add_assoc, hstep]; exact ih.trans Set.subset_union_left
  have hbig : ∀ s, t ≤ s → d < (Nat.digits 10 (moves s).value).length := by
    intro s hs
    by_contra hle
    push_neg at hle
    have hlt : (moves s).value < 10 ^ d :=
      lt_of_lt_of_le (Nat.lt_base_pow_length_digits (by norm_num))
        (Nat.pow_le_pow_right (by norm_num) hle)
    obtain ⟨s', hs', heq⟩ := hused _ (hpos s) hlt
    have := hinj heq
    omega
  intro s hs
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  clear hs
  induction k with
  | zero => simpa using hcell
  | succ k ih =>
    rw [← add_assoc, hstep]
    rintro (h | h)
    · exact ih h
    · have hd := Set.disjoint_of_subset_left (hmono k) (hdisj (t + k))
      have h1 := hroom (moves (t + k)).start (moves (t + k)).vertical
        (Nat.digits 10 (moves (t + k)).value).length h hd
      have h2 := hbig (t + k) (by omega)
      omega
