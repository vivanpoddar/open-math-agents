import OMAStatements.S_mse_447334
import Mathlib

open OMA.S_mse_447334

theorem OMA.solution : type_of% @OMA.S_mse_447334.main := by
  intro C N
  set K := C + 1 with hK
  have hKpos : 0 < K := by omega
  let q : Fin K × Fin K → ℕ := fun ij => Nat.nth Nat.Prime (ij.2.val + ij.1.val * K)
  have hqp : ∀ ij, (q ij).Prime := fun ij => Nat.prime_nth_prime _
  have hqinj : Function.Injective q := by
    intro a b h
    have e := Nat.nth_injective Nat.infinite_setOfPred_prime h
    have e1 := congrArg (· % K) e
    have e2 := congrArg (· / K) e
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.2.isLt,
      Nat.mod_eq_of_lt b.2.isLt] at e1
    simp only [Nat.add_mul_div_right _ _ hKpos, Nat.div_eq_of_lt a.2.isLt,
      Nat.div_eq_of_lt b.2.isLt, zero_add] at e2
    exact Prod.ext (Fin.ext e2) (Fin.ext e1)
  have hcop : Set.Pairwise ((Finset.univ : Finset (Fin K × Fin K)) : Set _) (Function.onFun Nat.Coprime q) :=
    fun a _ b _ hab => (Nat.coprime_primes (hqp a) (hqp b)).mpr (hqinj.ne hab)
  have hne : ∀ ij ∈ (Finset.univ : Finset (Fin K × Fin K)), q ij ≠ 0 :=
    fun ij _ => (hqp ij).ne_zero
  obtain ⟨x, hx⟩ := Nat.chineseRemainderOfFinset (fun ij : Fin K × Fin K => ij.1.val) q
    Finset.univ hne hcop
  obtain ⟨x', hx'⟩ := Nat.chineseRemainderOfFinset (fun ij : Fin K × Fin K => ij.2.val) q
    Finset.univ hne hcop
  set M := ∏ ij : Fin K × Fin K, q ij with hM
  have hMq : ∀ ij, q ij ∣ M := fun ij => Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
  have hMpos : 0 < M := Finset.prod_pos (fun ij _ => (hqp ij).pos)
  set n := x + M * (N + K + 1) with hn
  have hn_ge : N + K + 1 ≤ n := le_add_left (Nat.le_mul_of_pos_left _ hMpos)
  set n' := x' + M * (n + K + 1) with hn'
  have hn'_ge : n + K + 1 ≤ n' := le_add_left (Nat.le_mul_of_pos_left _ hMpos)
  have hndiv : ∀ ij : Fin K × Fin K, q ij ∣ n - ij.1.val := by
    intro ij
    obtain ⟨r, hr⟩ := hMq ij
    have h1 : n % q ij = ij.1.val % q ij := by
      have := hx ij (Finset.mem_univ _)
      rw [hn, hr, mul_assoc, Nat.add_mul_mod_self_left]
      exact this
    have hle : ij.1.val ≤ n := by have := ij.1.isLt; omega
    exact (Nat.modEq_iff_dvd' hle).mp h1.symm
  have hn'div : ∀ ij : Fin K × Fin K, q ij ∣ n' - ij.2.val := by
    intro ij
    obtain ⟨r, hr⟩ := hMq ij
    have h1 : n' % q ij = ij.2.val % q ij := by
      have := hx' ij (Finset.mem_univ _)
      rw [hn', hr, mul_assoc, Nat.add_mul_mod_self_left]
      exact this
    have hle : ij.2.val ≤ n' := by have := ij.2.isLt; omega
    exact (Nat.modEq_iff_dvd' hle).mp h1.symm
  have hnot : ¬ Good n C := by
    intro hg
    obtain ⟨p, p', hp0, hp'0, h1, h2, h3, h4, hc⟩ := hg n' (by omega)
    let i : Fin K := ⟨n - p, by omega⟩
    let j : Fin K := ⟨n' - p', by omega⟩
    have d1 : q (i, j) ∣ p := by
      have h := hndiv (i, j)
      have : n - (n - p) = p := Nat.sub_sub_self h2
      simpa [i, this] using h
    have d2 : q (i, j) ∣ p' := by
      have h := hn'div (i, j)
      have : n' - (n' - p') = p' := Nat.sub_sub_self h4
      simpa [j, this] using h
    have hg1 := Nat.dvd_gcd d1 d2
    rw [Nat.Coprime.gcd_eq_one hc] at hg1
    exact (hqp (i, j)).one_lt.ne' (Nat.dvd_one.mp hg1)
  refine ⟨n, by omega, ?_⟩
  by_contra hle
  rw [not_lt] at hle
  have hgood : Good n n := by
    intro m hm
    exact ⟨1, m, one_pos, by omega, by omega, by omega, by omega, le_refl _,
      Nat.coprime_one_left _⟩
  have hmem : Good n (d n) := Nat.sInf_mem (s := {e : ℕ | Good n e}) ⟨n, hgood⟩
  apply hnot
  intro m hm
  obtain ⟨p, p', hp0, hp'0, h1, h2, h3, h4, hc⟩ := hmem m hm
  exact ⟨p, p', hp0, hp'0, by omega, h2, by omega, h4, hc⟩
