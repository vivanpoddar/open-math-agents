import OMAStatements.S_mse_3268475
import Mathlib

namespace OMA.P_mse_3268475
open OMA.S_mse_3268475

theorem key : ∀ (exponents : List ℕ) (n m : ℕ), follows exponents n m →
    2 ^ exponents.sum * m = 3 ^ exponents.length * n + correction exponents := by
  intro exponents
  induction exponents with
  | nil => intro n m h; simp only [follows] at h; subst h; simp [correction]
  | cons e es ih =>
    intro n m h
    obtain ⟨n', hn', hf⟩ := h
    have := ih n' m hf
    simp only [List.sum_cons, List.length_cons, correction, pow_add, pow_succ]
    calc 2 ^ e * 2 ^ es.sum * m = 2 ^ e * (2 ^ es.sum * m) := by ring
      _ = 2 ^ e * (3 ^ es.length * n' + correction es) := by rw [this]
      _ = 3 ^ es.length * (2 ^ e * n') + 2 ^ e * correction es := by ring
      _ = 3 ^ es.length * (3 * n + 1) + 2 ^ e * correction es := by rw [hn']
      _ = _ := by ring

end OMA.P_mse_3268475

open OMA.S_mse_3268475 OMA.P_mse_3268475 in
theorem OMA.solution : type_of% @OMA.S_mse_3268475.main := by
  intro exponents n m h
  have hk := key exponents n m h
  refine ⟨hk, ?_⟩
  rw [hk]
  show (3 ^ exponents.length * n + correction exponents) % n = correction exponents % n
  rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
