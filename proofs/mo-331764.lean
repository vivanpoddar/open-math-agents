import OMAStatements.S_mo_331764
import Mathlib

namespace OMA.P_mo_331764

open OMA.S_mo_331764

theorem minmod_facts (x y : ℝ) :
    0 ≤ minmod x y * (x - minmod x y) ∧ 0 ≤ minmod x y * (y - minmod x y) := by
  unfold minmod
  split_ifs with h1 h2
  · exact ⟨mul_nonneg (le_min h1.1 h1.2) (sub_nonneg.2 (min_le_left x y)),
      mul_nonneg (le_min h1.1 h1.2) (sub_nonneg.2 (min_le_right x y))⟩
  · exact ⟨mul_nonneg_of_nonpos_of_nonpos (max_le h2.1 h2.2) (sub_nonpos.2 (le_max_left x y)),
      mul_nonneg_of_nonpos_of_nonpos (max_le h2.1 h2.2) (sub_nonpos.2 (le_max_right x y))⟩
  · simp

theorem local_bound (a b m c k : ℝ) (hk : k = c * (1 - c) / 2) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (h1 : 0 ≤ m * (a - m)) (h2 : 0 ≤ m * (b - m)) :
    2 * k * (c * (m * a - a ^ 2) + (1 - c) * (m * b - b ^ 2)) + 2 * k ^ 2 * (a - m) ^ 2 +
      2 * k ^ 2 * (b - m) ^ 2 ≤ 0 := by
  have hk0 : 0 ≤ k := by rw [hk]; nlinarith
  have hck : 0 ≤ c - k := by rw [hk]; nlinarith
  have hck' : 0 ≤ 1 - c - k := by rw [hk]; nlinarith
  have hX : 0 ≤ a ^ 2 - m * a := by nlinarith [sq_nonneg (a - m)]
  have hY : 0 ≤ b ^ 2 - m * b := by nlinarith [sq_nonneg (b - m)]
  have e : 2 * k * (c * (m * a - a ^ 2) + (1 - c) * (m * b - b ^ 2)) + 2 * k ^ 2 * (a - m) ^ 2 +
      2 * k ^ 2 * (b - m) ^ 2 = -(2 * (k * (c - k)) * (a ^ 2 - m * a) +
        2 * (k * (1 - c - k)) * (b ^ 2 - m * b) + 2 * k ^ 2 * (m * (a - m)) +
        2 * k ^ 2 * (m * (b - m))) := by ring
  rw [e]
  have p1 := mul_nonneg (mul_nonneg hk0 hck) hX
  have p2 := mul_nonneg (mul_nonneg hk0 hck') hY
  have p3 := mul_nonneg (sq_nonneg k) h1
  have p4 := mul_nonneg (sq_nonneg k) h2
  linarith

end OMA.P_mo_331764

open OMA.S_mo_331764 in
theorem OMA.solution : type_of% @OMA.S_mo_331764.main := by
  intro n c hc0 hc1 u
  have shiftm : ∀ f : ZMod (n + 1) → ℝ, ∑ i, f (i - 1) = ∑ i, f i := fun f =>
    Fintype.sum_equiv (Equiv.subRight (1 : ZMod (n + 1))) _ _ (fun _ => rfl)
  have shiftp : ∀ f : ZMod (n + 1) → ℝ, ∑ i, f (i + 1) = ∑ i, f i := fun f =>
    Fintype.sum_equiv (Equiv.addRight (1 : ZMod (n + 1))) _ _ (fun _ => rfl)
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = c * (1 - c) / 2 := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := by rw [hk]; nlinarith
  obtain ⟨φ, hφ⟩ : ∃ φ : ZMod (n + 1) → ℝ, ∀ i, φ i =
      (c ^ 3 - 2 * c ^ 2) * u i ^ 2 + (c ^ 3 - 2 * c ^ 2 + c) * u (i + 1) ^ 2 +
      (-2 * c ^ 3 + 4 * c ^ 2 - 2 * c) * u i * u (i + 1) + (c ^ 3 - c ^ 2) * u i * slope u i +
      (-c ^ 3 + 2 * c ^ 2 - c) * u (i + 1) * slope u i := ⟨_, fun _ => rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ZMod (n + 1) → ℝ, ∀ i, R i =
      2 * k * (c * (slope u i * jump u i - jump u i ^ 2) +
        (1 - c) * (slope u i * jump u (i + 1) - jump u (i + 1) ^ 2)) +
      k ^ 2 * (slope u i - slope u (i - 1)) ^ 2 := ⟨_, fun _ => rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ZMod (n + 1) → ℝ, ∀ i, T i =
      2 * k ^ 2 * (jump u i - slope u (i - 1)) ^ 2 := ⟨_, fun _ => rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ZMod (n + 1) → ℝ, ∀ i, Q i =
      2 * k * (c * (slope u i * jump u i - jump u i ^ 2) +
        (1 - c) * (slope u i * jump u (i + 1) - jump u (i + 1) ^ 2)) +
      2 * k ^ 2 * (jump u i - slope u i) ^ 2 +
      2 * k ^ 2 * (jump u (i + 1) - slope u i) ^ 2 := ⟨_, fun _ => rfl⟩
  have hid : ∀ i, step c u i ^ 2 - u i ^ 2 = R i + φ i - φ (i - 1) := by
    intro i
    rw [hR, hφ, hφ, sub_add_cancel]
    simp only [step, jump, add_sub_cancel_right]
    rw [hk]
    ring
  have hRle : ∀ i, R i ≤ Q i + T i - T (i + 1) := by
    intro i
    rw [hR, hQ, hT, hT, add_sub_cancel_right]
    have : k ^ 2 * (slope u i - slope u (i - 1)) ^ 2 ≤
        2 * k ^ 2 * (jump u i - slope u i) ^ 2 + 2 * k ^ 2 * (jump u i - slope u (i - 1)) ^ 2 := by
      have h := sq_nonneg ((slope u i - jump u i) - (jump u i - slope u (i - 1)))
      have h2 : (slope u i - slope u (i - 1)) ^ 2 ≤
          2 * (jump u i - slope u i) ^ 2 + 2 * (jump u i - slope u (i - 1)) ^ 2 := by
        nlinarith
      nlinarith [sq_nonneg k]
    linarith
  have hQle : ∀ i, Q i ≤ 0 := by
    intro i
    rw [hQ]
    obtain ⟨h1, h2⟩ := OMA.P_mo_331764.minmod_facts (jump u i) (jump u (i + 1))
    have := OMA.P_mo_331764.local_bound (jump u i) (jump u (i + 1))
      (minmod (jump u i) (jump u (i + 1))) c k hk hc0 hc1 h1 h2
    exact this
  have hsum : ∑ i, step c u i ^ 2 - ∑ i, u i ^ 2 = ∑ i, R i := by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun i _ => hid i),
      Finset.sum_sub_distrib, Finset.sum_add_distrib, shiftm φ]
    ring
  have hRsum : ∑ i, R i ≤ ∑ i, Q i := by
    calc ∑ i, R i ≤ ∑ i, (Q i + T i - T (i + 1)) := Finset.sum_le_sum (fun i _ => hRle i)
      _ = ∑ i, Q i := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, shiftp T]
        ring
  have hQsum : ∑ i, Q i ≤ 0 := Finset.sum_nonpos (fun i _ => hQle i)
  linarith
