import OMAStatements.S_oeis_a105876
import Mathlib

open OMA.S_oeis_a105876 in
theorem OMA.solution : type_of% @OMA.S_oeis_a105876.main := by
  intro hA
  have hmax : ∀ k : ℕ, (∃ b : ℤ, b ^ k = -4) → k ≤ 1 := by
    rintro k ⟨b, hb⟩
    by_contra hk
    rw [not_le] at hk
    rcases Nat.even_or_odd k with he | ho
    · have := he.pow_nonneg b
      omega
    · have hn : b.natAbs ^ k = 4 := by
        have := congrArg Int.natAbs hb
        rwa [Int.natAbs_pow] at this
      rcases Nat.lt_or_ge b.natAbs 2 with h1 | h2
      · have : b.natAbs ^ k ≤ 1 := pow_le_one₀ (Nat.zero_le _) (by omega)
        omega
      · have hk3 : 3 ≤ k := by obtain ⟨j, rfl⟩ := ho; omega
        have : 2 ^ 3 ≤ b.natAbs ^ k :=
          (Nat.pow_le_pow_left h2 3).trans (Nat.pow_le_pow_right (by omega) hk3)
        omega
  have hsq : ¬ IsSquare (-4 : ℤ) := by
    rintro ⟨r, hr⟩
    nlinarith [mul_self_nonneg r]
  have h := hA (-4) 1 (-1) 2 (by norm_num) hsq ⟨-4, by norm_num⟩ hmax
    isUnit_neg_one.squarefree (by norm_num)
  have hd : artinDensity 1 (-1) = artinConstant := by
    unfold artinDensity
    rw [if_neg (by decide)]
    unfold artinFactor artinConstant
    congr 1
    funext q
    rw [if_neg (Nat.Prime.not_dvd_one q.2)]
  rwa [hd] at h
