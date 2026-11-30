import OMAStatements.S_mo_126161
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_126161.main := by
  intro m n
  refine ⟨Finset.Icc 1 m ×ˢ Finset.Icc 1 n, by simp, ?_⟩
  rintro ⟨x, y⟩ hz
  simp only [Finset.mem_product, Finset.mem_Icc] at hz
  obtain ⟨⟨hx1, hxm⟩, ⟨hy1, hyn⟩⟩ := hz
  refine ⟨by simp only; omega, by simp only; omega, ?_⟩
  simp only
  have h1 : (2 * n + 1) * x ≤ (2 * n + 1) * m := Nat.mul_le_mul_left _ hxm
  have h2 : (2 * m + 1) * y ≤ (2 * m + 1) * n := Nat.mul_le_mul_left _ hyn
  nlinarith
