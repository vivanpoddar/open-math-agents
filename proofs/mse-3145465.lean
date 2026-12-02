import OMAStatements.S_mse_3145465
import Mathlib

namespace OMA.P_mse_3145465
open OMA.S_mse_3145465

theorem sound {n : ℕ} (D : List (Clause n)) (C : Clause n) (h : Marked D C) :
    ∀ x, satisfiesClause C x → ∃ A ∈ D, satisfiesClause A x := by
  induction h with
  | input hC => exact fun x hx => ⟨_, hC, hx⟩
  | child i b _ _ ih =>
    intro x hx
    exact ih x (fun l hl => hx l (List.mem_cons_of_mem _ hl))
  | @merge C i _ _ ih1 ih2 =>
    intro x hx
    cases hxi : x i
    · apply ih2 x
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact hxi
      · exact hx l hl
    · apply ih1 x
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact hxi
      · exact hx l hl

end OMA.P_mse_3145465

open OMA.S_mse_3145465 in
theorem OMA.solution : type_of% @OMA.S_mse_3145465.main := by
  intro n D
  refine ⟨fun C hC => OMA.P_mse_3145465.sound D C hC, ?_⟩
  intro hall x
  let C : Clause n := [((0 : Fin (n + 3)), x 0), ((1 : Fin (n + 3)), x 1), ((2 : Fin (n + 3)), x 2)]
  have hn1 : 1 % (n + 3) = 1 := Nat.mod_eq_of_lt (by omega)
  have hn2 : 2 % (n + 3) = 2 := Nat.mod_eq_of_lt (by omega)
  have hnd : (C.map Prod.fst).Nodup := by
    simp only [C, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.mem_nil_iff,
      or_false, not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨?_, ?_⟩
    · rintro (h | h) <;> simp [Fin.ext_iff, hn1, hn2] at h
    · intro h; simp [Fin.ext_iff, hn1, hn2] at h
  have hm := hall C rfl hnd
  refine OMA.P_mse_3145465.sound D C hm x ?_
  intro l hl
  simp only [C, List.mem_cons, List.mem_nil_iff, or_false] at hl
  rcases hl with rfl | rfl | rfl <;> rfl
