import OMAStatements.S_mse_2271294
import Mathlib

namespace OMA.P_mse_2271294
open OMA.S_mse_2271294

theorem cost_snoc {V : Type} (D : V → V → ℝ) (fin : V) (zs : List V) (y : V) :
    ∀ s : V, cost D fin s (zs ++ [y]) = cost D y s zs + D y fin := by
  induction zs with
  | nil => intro s; simp [cost]
  | cons z zs ih => intro s; simp only [List.cons_append, cost, ih]; ring

theorem cost_rev {V : Type} (D : V → V → ℝ) (hs : ∀ a b, D a b = D b a) (f : V) :
    ∀ (ys : List V) (x : V), cost D f x ys = cost D x f ys.reverse := by
  intro ys
  induction ys with
  | nil => intro x; simp [cost, hs]
  | cons y ys ih =>
    intro x
    rw [List.reverse_cons, cost_snoc, cost, ih y, hs x y]
    ring

theorem dich {V : Type} (u v : V) (hne : u ≠ v) :
    ∀ xs : List V, u ∈ xs → v ∈ xs → before u v xs ∨ before v u xs := by
  intro xs
  induction xs with
  | nil => intro hu; simp at hu
  | cons x xs ih =>
    intro hu hv
    by_cases hxu : x = u
    · subst hxu
      have hv' : v ∈ xs := by
        rcases List.mem_cons.mp hv with h | h
        · exact absurd h.symm hne
        · exact h
      obtain ⟨b, c, rfl⟩ := List.append_of_mem hv'
      exact Or.inl ⟨[], b, c, rfl⟩
    · by_cases hxv : x = v
      · subst hxv
        have hu' : u ∈ xs := by
          rcases List.mem_cons.mp hu with h | h
          · exact absurd h.symm hxu
          · exact h
        obtain ⟨b, c, rfl⟩ := List.append_of_mem hu'
        exact Or.inr ⟨[], b, c, rfl⟩
      · have hu' : u ∈ xs := by
          rcases List.mem_cons.mp hu with h | h
          · exact absurd h.symm hxu
          · exact h
        have hv' : v ∈ xs := by
          rcases List.mem_cons.mp hv with h | h
          · exact absurd h.symm hxv
          · exact h
        rcases ih hu' hv' with ⟨a, b, c, h⟩ | ⟨a, b, c, h⟩
        · exact Or.inl ⟨x :: a, b, c, by rw [h]; rfl⟩
        · exact Or.inr ⟨x :: a, b, c, by rw [h]; rfl⟩

end OMA.P_mse_2271294

open OMA.S_mse_2271294 OMA.P_mse_2271294 in
theorem OMA.solution : type_of% @OMA.S_mse_2271294.main := by
  intro V D hs depot u v hne xs hu hv
  rcases dich u v hne xs hu hv with h | h
  · exact ⟨xs, List.Perm.refl _, h, rfl⟩
  · refine ⟨xs.reverse, List.reverse_perm xs, ?_, (cost_rev D hs depot xs depot).symm⟩
    obtain ⟨a, b, c, rfl⟩ := h
    exact ⟨c.reverse, b.reverse, a.reverse, by simp⟩
