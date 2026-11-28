import OMAStatements.S_oeis_a087412
import Mathlib

namespace OMA.P087412

open OMA.S_oeis_a087412

/-- Cubes modulo 3m only depend on the residue modulo m when 3 ∣ m. -/
lemma cube_lift (m a b : ℤ) (h3 : (3 : ℤ) ∣ m) (h : a ≡ b [ZMOD m]) : a ^ 3 ≡ b ^ 3 [ZMOD 3 * m] := by
  obtain ⟨j, rfl⟩ := h3
  obtain ⟨k, hk⟩ := h.symm.dvd
  have hb : a = b + 3 * j * k := by linarith
  rw [Int.modEq_iff_dvd]
  refine ⟨-(b ^ 2 * k + 3 * b * j * k ^ 2 + 3 * j ^ 2 * k ^ 3), ?_⟩
  rw [hb]
  ring

/-- A cube congruent to 1 modulo 9 comes from a number congruent to 1 modulo 3. -/
lemma mod3_of_cube (y : ℤ) (h : y ^ 3 ≡ 1 [ZMOD 9]) : y ≡ 1 [ZMOD 3] := by
  have h1 : y % 9 = 0 ∨ y % 9 = 1 ∨ y % 9 = 2 ∨ y % 9 = 3 ∨ y % 9 = 4 ∨ y % 9 = 5 ∨ y % 9 = 6 ∨ y % 9 = 7 ∨ y % 9 = 8 := by
    omega
  have h2 : y ^ 3 % 9 = 1 := h
  have h3 : (y % 9) ^ 3 % 9 = y ^ 3 % 9 := (Int.mod_modEq y 9).pow 3
  rw [← h3] at h2
  have : y % 3 = 1 := by
    rcases h1 with h | h | h | h | h | h | h | h | h <;> rw [h] at h2 <;> omega
  exact this

/-- Injectivity of cubing on residues congruent to 1 modulo 3. -/
lemma cube_inj (e : ℕ) (y z : ℤ) (hy : y ≡ 1 [ZMOD 3]) (hz : z ≡ 1 [ZMOD 3])
    (h : y ^ 3 ≡ z ^ 3 [ZMOD 3 ^ (e + 1)]) : y ≡ z [ZMOD 3 ^ e] := by
  obtain ⟨a, ha⟩ := hy.symm.dvd
  obtain ⟨b, hb⟩ := hz.symm.dvd
  have hya : y = 1 + 3 * a := by linarith
  have hzb : z = 1 + 3 * b := by linarith
  have hd := h.symm.dvd
  -- y^3 - z^3 = (y - z) * 3 * u with u ≡ 1 mod 3
  have hfac : y ^ 3 - z ^ 3 = (y - z) * (3 * (1 + 3 * (a + b + a ^ 2 + a * b + b ^ 2))) := by
    rw [hya, hzb]
    ring
  rw [hfac, pow_succ, mul_comm (3 ^ e : ℤ) 3, ← mul_assoc, mul_comm (y - z) 3, mul_assoc] at hd
  have hd2 : (3 : ℤ) ^ e ∣ (y - z) * (1 + 3 * (a + b + a ^ 2 + a * b + b ^ 2)) :=
    (mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)).mp hd
  have hcop : IsCoprime ((3 : ℤ) ^ e) (1 + 3 * (a + b + a ^ 2 + a * b + b ^ 2)) := by
    apply IsCoprime.pow_left
    exact ⟨-(a + b + a ^ 2 + a * b + b ^ 2), 1, by ring⟩
  have := hcop.dvd_of_dvd_mul_right hd2
  exact (Int.modEq_iff_dvd.mpr this).symm

/-- Existence of cube roots of numbers congruent to 1 modulo 9 (Hensel lifting). -/
lemma cube_root_exists (e : ℕ) (t : ℤ) (ht : t ≡ 1 [ZMOD 9]) : ∃ y : ℤ, y ^ 3 ≡ t [ZMOD 3 ^ (e + 2)] := by
  induction e with
  | zero =>
    refine ⟨1, ?_⟩
    norm_num
    exact ht.symm
  | succ e ih =>
    obtain ⟨y, hy⟩ := ih
    have h9 : y ^ 3 ≡ 1 [ZMOD 9] := by
      have : y ^ 3 ≡ t [ZMOD 9] := hy.of_dvd ⟨3 ^ e, by ring⟩
      exact this.trans ht
    obtain ⟨a, ha⟩ := (mod3_of_cube y h9).symm.dvd
    have hya : y = 1 + 3 * a := by linarith
    obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd.mp hy)
    have ht' : t = y ^ 3 + 3 ^ (e + 2) * k := by linarith
    refine ⟨y + k * 3 ^ (e + 1), ?_⟩
    rw [Int.modEq_iff_dvd]
    refine ⟨-(k * a * (2 + 3 * a)) - y * k ^ 2 * 3 ^ e - k ^ 3 * (3 ^ e) ^ 2, ?_⟩
    rw [ht', hya]
    ring

/-- The cube roots of t modulo 3^(e+2) form one residue class modulo 3^(e+1). -/
lemma cube_root_class (e : ℕ) (t : ℤ) (ht : t ≡ 1 [ZMOD 9]) :
    ∃ u : ℤ, ∀ y : ℤ, y ^ 3 ≡ t [ZMOD 3 ^ (e + 2)] ↔ y ≡ u [ZMOD 3 ^ (e + 1)] := by
  obtain ⟨u, hu⟩ := cube_root_exists e t ht
  have h9 : ∀ y : ℤ, y ^ 3 ≡ t [ZMOD 3 ^ (e + 2)] → y ≡ 1 [ZMOD 3] := by
    intro y hy
    have : y ^ 3 ≡ t [ZMOD 9] := hy.of_dvd ⟨3 ^ e, by ring⟩
    exact mod3_of_cube y (this.trans ht)
  refine ⟨u, fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · exact cube_inj (e + 1) y u (h9 y hy) (h9 u hu) (hy.trans hu.symm)
  · have h := cube_lift (3 ^ (e + 1)) y u ⟨3 ^ e, by ring⟩ hy
    rw [show (3 : ℤ) * 3 ^ (e + 1) = 3 ^ (e + 2) from by ring] at h
    exact h.trans hu

/-- A residue class modulo m has exactly three representatives below 3m. -/
lemma count_class (m u : ℕ) (hm : 0 < m) (hu : u < m) :
    ((Finset.range (3 * m)).filter (fun y => y % m = u)).card = 3 := by
  have h : (Finset.range (3 * m)).filter (fun y => y % m = u) = {u, u + m, u + 2 * m} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := Nat.div_add_mod y m
      have h4 : y / m < 3 := Nat.div_lt_of_lt_mul (by linarith)
      rw [h2] at h3
      obtain ⟨q, hq⟩ : ∃ q, y / m = q := ⟨_, rfl⟩
      rw [hq] at h3 h4
      have h5 : q = 0 ∨ q = 1 ∨ q = 2 := by omega
      rcases h5 with h5 | h5 | h5
      · left
        rw [h5] at h3
        linarith
      · right
        left
        rw [h5] at h3
        linarith
      · right
        right
        rw [h5] at h3
        linarith
    · rintro (h | h | h)
      · subst h
        exact ⟨by omega, Nat.mod_eq_of_lt hu⟩
      · subst h
        refine ⟨by omega, ?_⟩
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hu]
      · subst h
        refine ⟨by omega, ?_⟩
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]
  rw [h, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp only [Finset.mem_singleton]
    omega
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

/-- The number of cube roots of t (congruent to 1 modulo 9) below 3^(e+2). -/
lemma root_count (e t : ℕ) (ht : t % 9 = 1) :
    ((Finset.range (3 ^ (e + 2))).filter (fun y => y ^ 3 ≡ t [MOD 3 ^ (e + 2)])).card = 3 := by
  have ht' : (t : ℤ) ≡ 1 [ZMOD 9] := by
    unfold Int.ModEq
    omega
  obtain ⟨u, hu⟩ := cube_root_class e (t : ℤ) ht'
  have hmpos : (0 : ℤ) < ((3 ^ (e + 1) : ℕ) : ℤ) := by positivity
  have hu0 : 0 ≤ u % ((3 ^ (e + 1) : ℕ) : ℤ) := Int.emod_nonneg _ (ne_of_gt hmpos)
  have hu1 : u % ((3 ^ (e + 1) : ℕ) : ℤ) < ((3 ^ (e + 1) : ℕ) : ℤ) := Int.emod_lt_of_pos _ hmpos
  obtain ⟨u', hu'⟩ : ∃ u' : ℕ, (u' : ℤ) = u % ((3 ^ (e + 1) : ℕ) : ℤ) := ⟨_, Int.toNat_of_nonneg hu0⟩
  have hu'lt : u' < 3 ^ (e + 1) := by
    have : (u' : ℤ) < ((3 ^ (e + 1) : ℕ) : ℤ) := by rw [hu']; exact hu1
    exact_mod_cast this
  have hfil : (Finset.range (3 ^ (e + 2))).filter (fun y => y ^ 3 ≡ t [MOD 3 ^ (e + 2)])
      = (Finset.range (3 * 3 ^ (e + 1))).filter (fun y => y % 3 ^ (e + 1) = u') := by
    rw [show 3 * 3 ^ (e + 1) = 3 ^ (e + 2) from by ring]
    apply Finset.filter_congr
    intro y _
    have h1 : (y ^ 3 ≡ t [MOD 3 ^ (e + 2)]) ↔ ((y : ℤ) ^ 3 ≡ (t : ℤ) [ZMOD 3 ^ (e + 2)]) := by
      rw [← Int.natCast_modEq_iff]
      push_cast
      rfl
    rw [h1, hu y]
    unfold Int.ModEq
    constructor
    · intro h
      have h2 : ((y % 3 ^ (e + 1) : ℕ) : ℤ) = (u' : ℤ) := by
        rw [hu']
        push_cast
        exact h
      exact_mod_cast h2
    · intro h
      have h2 : ((y % 3 ^ (e + 1) : ℕ) : ℤ) = (u' : ℤ) := by exact_mod_cast h
      rw [hu'] at h2
      push_cast at h2 ⊢
      exact h2
  rw [hfil]
  exact count_class (3 ^ (e + 1)) u' (by positivity) hu'lt

/-- Multiples of three below 3m. -/
lemma count_mult (m : ℕ) : ∑ x ∈ Finset.range (3 * m), (if x % 3 = 0 then 3 else 0) = 3 * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 3 * (m + 1) = 3 * m + 1 + 1 + 1 from by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, if_pos (by omega), if_neg (by omega), if_neg (by omega)]

lemma excl9 : ∀ r < 9, ∀ s < 9, (r ^ 3 + s ^ 3) % 9 = 1 →
    (r % 3 = 0 ∧ s % 3 ≠ 0) ∨ (r % 3 ≠ 0 ∧ s % 3 = 0) := by decide

/-- In a solution exactly one coordinate is divisible by three. -/
lemma excl (e x y : ℕ) (h : x ^ 3 + y ^ 3 ≡ 1 [MOD 3 ^ (e + 2)]) :
    (x % 3 = 0 ∧ y % 3 ≠ 0) ∨ (x % 3 ≠ 0 ∧ y % 3 = 0) := by
  have h9 : x ^ 3 + y ^ 3 ≡ 1 [MOD 9] := h.of_dvd ⟨3 ^ e, by ring⟩
  have h1 : (x ^ 3 + y ^ 3) % 9 = 1 := h9
  have h2 : ((x % 9) ^ 3 + (y % 9) ^ 3) % 9 = 1 :=
    (((Nat.mod_modEq x 9).pow 3).add ((Nat.mod_modEq y 9).pow 3)).trans h9
  have h3 := excl9 (x % 9) (Nat.mod_lt _ (by norm_num)) (y % 9) (Nat.mod_lt _ (by norm_num)) h2
  rw [Nat.mod_mod_of_dvd x (by norm_num : 3 ∣ 9), Nat.mod_mod_of_dvd y (by norm_num : 3 ∣ 9)] at h3
  exact h3

/-- For x divisible by three, the equation in y has exactly three solutions. -/
lemma row_count (e x : ℕ) (hx : x % 3 = 0) :
    ((Finset.range (3 ^ (e + 2))).filter (fun y => x ^ 3 + y ^ 3 ≡ 1 [MOD 3 ^ (e + 2)])).card = 3 := by
  have hn : 1 ≤ 3 ^ (e + 2) := Nat.one_le_pow _ _ (by norm_num)
  have h9 : 9 ∣ x ^ 3 * (3 ^ (e + 2) - 1) := by
    obtain ⟨q, rfl⟩ : 3 ∣ x := Nat.dvd_of_mod_eq_zero hx
    exact ⟨3 * q ^ 3 * (3 ^ (e + 2) - 1), by ring⟩
  obtain ⟨c, hc⟩ := h9
  have ht : (1 + x ^ 3 * (3 ^ (e + 2) - 1)) % 9 = 1 := by
    rw [hc]
    omega
  refine Eq.trans ?_ (root_count e (1 + x ^ 3 * (3 ^ (e + 2) - 1)) ht)
  congr 1
  apply Finset.filter_congr
  intro y _
  have key : 1 + x ^ 3 * (3 ^ (e + 2) - 1) + x ^ 3 = 1 + x ^ 3 * 3 ^ (e + 2) := by
    have : x ^ 3 * (3 ^ (e + 2) - 1) + x ^ 3 = x ^ 3 * 3 ^ (e + 2) := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
    omega
  have h1 : 1 + x ^ 3 * 3 ^ (e + 2) ≡ 1 [MOD 3 ^ (e + 2)] := by
    unfold Nat.ModEq
    rw [Nat.add_mul_mod_self_right]
  constructor
  · intro h
    have h2 : y ^ 3 + x ^ 3 ≡ 1 + x ^ 3 * (3 ^ (e + 2) - 1) + x ^ 3 [MOD 3 ^ (e + 2)] := by
      rw [key, add_comm (y ^ 3) (x ^ 3)]
      exact h.trans h1.symm
    exact Nat.ModEq.add_right_cancel' _ h2
  · intro h
    have h2 : y ^ 3 + x ^ 3 ≡ 1 + x ^ 3 * (3 ^ (e + 2) - 1) + x ^ 3 [MOD 3 ^ (e + 2)] := h.add_right _
    rw [key, add_comm (y ^ 3) (x ^ 3)] at h2
    exact h2.trans h1

theorem count_all (e : ℕ) : a (3 ^ (e + 2)) = 2 * 3 ^ (e + 2) := by
  have hsum : a (3 ^ (e + 2)) = ∑ x ∈ Finset.range (3 ^ (e + 2)), ∑ y ∈ Finset.range (3 ^ (e + 2)),
      (if x ^ 3 + y ^ 3 ≡ 1 [MOD 3 ^ (e + 2)] then 1 else 0) := by
    unfold a
    rw [Finset.card_filter, Fintype.sum_prod_type,
      ← Fin.sum_univ_eq_sum_range (fun x => ∑ y ∈ Finset.range (3 ^ (e + 2)),
        (if x ^ 3 + y ^ 3 ≡ 1 [MOD 3 ^ (e + 2)] then 1 else 0)) (3 ^ (e + 2))]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← Fin.sum_univ_eq_sum_range (fun y => (if (x : ℕ) ^ 3 + y ^ 3 ≡ 1 [MOD 3 ^ (e + 2)] then 1 else 0))
      (3 ^ (e + 2))]
  have hsplit : ∀ x y : ℕ, (if x ^ 3 + y ^ 3 ≡ 1 [MOD 3 ^ (e + 2)] then 1 else 0)
      = (if x % 3 = 0 then (if x ^ 3 + y ^ 3 ≡ 1 [MOD 3 ^ (e + 2)] then 1 else 0) else 0)
        + (if y % 3 = 0 then (if y ^ 3 + x ^ 3 ≡ 1 [MOD 3 ^ (e + 2)] then 1 else 0) else 0) := by
    intro x y
    by_cases hQ : x ^ 3 + y ^ 3 ≡ 1 [MOD 3 ^ (e + 2)]
    · have hQ' : y ^ 3 + x ^ 3 ≡ 1 [MOD 3 ^ (e + 2)] := by rw [add_comm (y ^ 3) (x ^ 3)]; exact hQ
      rcases excl e x y hQ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [hQ, h1, h2]
      · simp [hQ, hQ', h1, h2]
    · have hQ' : ¬ (y ^ 3 + x ^ 3 ≡ 1 [MOD 3 ^ (e + 2)]) := by rw [add_comm (y ^ 3) (x ^ 3)]; exact hQ
      simp [hQ, hQ']
  have hrow : ∑ x ∈ Finset.range (3 ^ (e + 2)), ∑ y ∈ Finset.range (3 ^ (e + 2)),
      (if x % 3 = 0 then (if x ^ 3 + y ^ 3 ≡ 1 [MOD 3 ^ (e + 2)] then 1 else 0) else 0) = 3 ^ (e + 2) := by
    have h1 : ∀ x ∈ Finset.range (3 ^ (e + 2)), ∑ y ∈ Finset.range (3 ^ (e + 2)),
        (if x % 3 = 0 then (if x ^ 3 + y ^ 3 ≡ 1 [MOD 3 ^ (e + 2)] then 1 else 0) else 0)
        = (if x % 3 = 0 then 3 else 0) := by
      intro x _
      by_cases hx : x % 3 = 0
      · simp only [if_pos hx]
        rw [← Finset.card_filter, row_count e x hx]
      · simp only [if_neg hx]
        exact Finset.sum_const_zero
    rw [Finset.sum_congr rfl h1, show 3 ^ (e + 2) = 3 * 3 ^ (e + 1) from by ring, count_mult]
  have hs2 : ∑ x ∈ Finset.range (3 ^ (e + 2)), ∑ y ∈ Finset.range (3 ^ (e + 2)),
      (if x ^ 3 + y ^ 3 ≡ 1 [MOD 3 ^ (e + 2)] then 1 else 0)
      = ∑ x ∈ Finset.range (3 ^ (e + 2)), ∑ y ∈ Finset.range (3 ^ (e + 2)),
        ((if x % 3 = 0 then (if x ^ 3 + y ^ 3 ≡ 1 [MOD 3 ^ (e + 2)] then 1 else 0) else 0)
          + (if y % 3 = 0 then (if y ^ 3 + x ^ 3 ≡ 1 [MOD 3 ^ (e + 2)] then 1 else 0) else 0)) :=
    Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => hsplit x y))
  rw [hsum, hs2]
  simp only [Finset.sum_add_distrib]
  rw [hrow, Finset.sum_comm, hrow]
  ring

end OMA.P087412

theorem OMA.solution : type_of% @OMA.S_oeis_a087412.main := by
  intro e he
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 2 := ⟨e - 2, by omega⟩
  exact OMA.P087412.count_all k
