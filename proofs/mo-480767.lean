import OMAStatements.S_mo_480767
import Mathlib

open OMA.S_mo_480767

theorem OMA.solution : type_of% @OMA.S_mo_480767.main := by
  intro n a
  obtain ⟨s₀, -, hs₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n → Bool))
    (fun s => |signedSum a s|) Finset.univ_nonempty
  have hmin : ∀ s, |signedSum a s₀| ≤ |signedSum a s| := fun s => hs₀ s (Finset.mem_univ s)
  set e := Real.exp (-|signedSum a s₀| / 2) with he
  have hepos : 0 < e := Real.exp_pos _
  have h2pos : (0 : ℝ) < 2 ^ n := by positivity
  have hcard : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hle : ∀ s, Real.exp (-|signedSum a s| / 2) ≤ e := by
    intro s
    apply Real.exp_le_exp.2
    have := hmin s
    linarith
  refine ⟨s₀, hmin, div_pos hepos h2pos, ?_, ?_, ?_⟩
  · unfold rademacherExpectation
    apply div_le_div_of_nonneg_right _ h2pos.le
    exact Finset.single_le_sum (f := fun s => Real.exp (-|signedSum a s| / 2))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ s₀)
  · unfold rademacherExpectation
    rw [div_le_iff₀ h2pos]
    calc (∑ s : Fin n → Bool, Real.exp (-|signedSum a s| / 2))
        ≤ ∑ _s : Fin n → Bool, e := Finset.sum_le_sum (fun s _ => hle s)
      _ = e * 2 ^ n := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        push_cast
        ring
  · field_simp
