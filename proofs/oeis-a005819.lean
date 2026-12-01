import OMAStatements.S_oeis_a005819
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a005819.main := by
  intro n hn
  unfold OMA.S_oeis_a005819.a
  rw [if_neg (by omega)]
  have hmem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩
  have h1 : (n - 1 + 1) * Nat.totient 1 ≤ ∑ i ∈ Finset.Icc 1 n, (n - i + 1) * Nat.totient i :=
    Finset.single_le_sum (f := fun i => (n - i + 1) * Nat.totient i)
      (fun i _ => Nat.zero_le _) hmem
  have h2 : 1 ≤ (n - 1 + 1) * Nat.totient 1 := by
    rw [Nat.totient_one, mul_one]
    omega
  omega
