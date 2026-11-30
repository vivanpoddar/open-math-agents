import OMAStatements.S_mo_136781
import Mathlib

open OMA.S_mo_136781

namespace OMA.P_mo_136781

theorem bern {B x γ : ℝ} (hB : 0 < B) (hx : 0 ≤ B + x) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (B + x) ^ γ ≤ B ^ γ + γ * B ^ γ * x / B := by
  have h1 : B + x = B * (1 + x / B) := by field_simp
  have hs : -1 ≤ x / B := by
    rw [le_div_iff₀ hB]; linarith
  have h2 : 0 ≤ 1 + x / B := by linarith
  rw [h1, Real.mul_rpow hB.le h2]
  have h3 := rpow_one_add_le_one_add_mul_self hs hγ0 hγ1
  have hBp : 0 < B ^ γ := Real.rpow_pos_of_pos hB γ
  calc B ^ γ * (1 + x / B) ^ γ ≤ B ^ γ * (1 + γ * (x / B)) :=
        mul_le_mul_of_nonneg_left h3 hBp.le
    _ = B ^ γ + γ * B ^ γ * x / B := by ring

end OMA.P_mo_136781

theorem OMA.solution : type_of% @OMA.S_mo_136781.main := by
  intro ι _ _ _ a b γ hγ0 hγ1 ha hb
  classical
  set 𝒮 := (Finset.univ : Finset (Finset ι)).filter Finset.Nonempty with h𝒮
  have hne : 𝒮.Nonempty := ⟨Finset.univ, by simp [𝒮, Finset.univ_nonempty]⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image 𝒮 (score a b γ) hne
  have hSne : S.Nonempty := by simpa [𝒮] using hS
  have hopt : ∀ T : Finset ι, T.Nonempty → score a b γ T ≤ score a b γ S :=
    fun T hT => hmax T (by simp [𝒮, hT])
  refine ⟨S, hSne, hopt, ?_⟩
  intro i hi j hj
  set A := ∑ k ∈ S, a k with hA
  set B := ∑ k ∈ S, b k with hB
  have hA0 : 0 < A := Finset.sum_pos (fun k _ => ha k) hSne
  have hB0 : 0 < B := Finset.sum_pos (fun k _ => hb k) hSne
  have hBg : 0 < B ^ γ := Real.rpow_pos_of_pos hB0 γ
  -- outside elements
  have hout : a j / b j ≤ γ * A / B := by
    have h1 := hopt (insert j S) (Finset.insert_nonempty j S)
    simp only [score, Finset.sum_insert hj] at h1
    rw [← hA, ← hB] at h1
    have hBj : 0 < (b j + B) ^ γ := Real.rpow_pos_of_pos (by linarith [hb j]) γ
    rw [div_le_div_iff₀ hBj hBg] at h1
    have h2 := OMA.P_mo_136781.bern hB0 (show 0 ≤ B + b j by linarith [hb j]) hγ0.le hγ1.le
    rw [add_comm (b j) B] at h1
    have h3 : (a j + A) * B ^ γ ≤ A * (B ^ γ + γ * B ^ γ * b j / B) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 hA0.le)
    have h4 : a j * B ^ γ ≤ γ * A * b j / B * B ^ γ := by
      have : A * (B ^ γ + γ * B ^ γ * b j / B) = A * B ^ γ + γ * A * b j / B * B ^ γ := by ring
      nlinarith
    have h5 : a j ≤ γ * A * b j / B := le_of_mul_le_mul_right h4 hBg
    rw [div_le_iff₀ (hb j)]
    calc a j ≤ γ * A * b j / B := h5
      _ = γ * A / B * b j := by ring
  -- inside elements
  by_cases hsing : (S.erase i).Nonempty
  · have h1 := hopt (S.erase i) hsing
    simp only [score] at h1
    rw [Finset.sum_erase_eq_sub hi, Finset.sum_erase_eq_sub hi, ← hA, ← hB] at h1
    have hBi : 0 < B - b i := by
      have := Finset.sum_pos (fun k _ => hb k) hsing
      rwa [Finset.sum_erase_eq_sub hi] at this
    have hBig : 0 < (B - b i) ^ γ := Real.rpow_pos_of_pos hBi γ
    rw [div_le_div_iff₀ hBig hBg] at h1
    have h2 := OMA.P_mo_136781.bern hB0 (show 0 ≤ B + -b i by linarith) hγ0.le hγ1.le
    rw [← sub_eq_add_neg] at h2
    have h3 : (A - a i) * B ^ γ ≤ A * (B ^ γ + γ * B ^ γ * -b i / B) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 hA0.le)
    have h4 : γ * A * b i / B * B ^ γ ≤ a i * B ^ γ := by
      have : A * (B ^ γ + γ * B ^ γ * -b i / B) = A * B ^ γ - γ * A * b i / B * B ^ γ := by ring
      nlinarith
    have h5 : γ * A * b i / B ≤ a i := le_of_mul_le_mul_right h4 hBg
    have h6 : γ * A / B ≤ a i / b i := by
      rw [le_div_iff₀ (hb i)]
      calc γ * A / B * b i = γ * A * b i / B := by ring
        _ ≤ a i := h5
    linarith
  · have hSi : S = {i} := by
      rw [Finset.not_nonempty_iff_eq_empty] at hsing
      ext k; constructor
      · intro hk
        rw [Finset.mem_singleton]
        by_contra hki
        have : k ∈ S.erase i := Finset.mem_erase.2 ⟨hki, hk⟩
        rw [hsing] at this; simp at this
      · intro hk; rw [Finset.mem_singleton.1 hk]; exact hi
    have hAi : A = a i := by rw [hA, hSi, Finset.sum_singleton]
    have hBi : B = b i := by rw [hB, hSi, Finset.sum_singleton]
    rw [hAi, hBi] at hout
    have : γ * a i / b i ≤ a i / b i := by
      rw [mul_div_assoc]
      have : 0 < a i / b i := div_pos (ha i) (hb i)
      nlinarith
    linarith
