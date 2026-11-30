import OMAStatements.S_mo_118102
import Mathlib

open scoped IsMulCommutative in
theorem OMA.solution : type_of% @OMA.S_mo_118102.main := by
  intro G _ C hC hidx g h
  haveI : C.FiniteIndex := ⟨hidx⟩
  have key : ∀ (x : G) (k : ℕ) (g₀ : G), g₀⁻¹ * x ^ k * g₀ ∈ C →
      g₀⁻¹ * x ^ k * g₀ = x ^ k := by
    intro x k g₀ hk
    have hc := Subgroup.mem_center_iff.1 (hC hk) g₀
    calc g₀⁻¹ * x ^ k * g₀ = (g₀ * (g₀⁻¹ * x ^ k * g₀)) * g₀⁻¹ := by rw [hc]; group
      _ = x ^ k := by group
  let ϕ : C →* Subgroup.center G := Subgroup.inclusion hC
  have ht : ∀ x : G, ((MonoidHom.transfer ϕ x : Subgroup.center G) : G) = x ^ C.index := by
    intro x
    rw [MonoidHom.transfer_eq_pow ϕ x (key x)]
    rfl
  refine ⟨MonoidHom.transfer_eq_pow_aux g (key g), ?_⟩
  rw [← ht, ← ht, ← ht, map_mul]
  rfl
