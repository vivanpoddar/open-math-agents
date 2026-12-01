import OMAStatements.S_mo_488758
import Mathlib

open OMA.S_mo_488758

namespace OMA.P_mo_488758

abbrev T := FreeMagma Unit

def ht : T → ℕ
  | .of _ => 0
  | .mul a b => max (ht a) (ht b) + 1

def len : T → ℕ
  | .of _ => 1
  | .mul a b => len a + len b

inductive Ctx
  | hole
  | left (c : Ctx) (r : T)
  | right (l : T) (c : Ctx)

def plug : Ctx → T → T
  | .hole, s => s
  | .left c r, s => .mul (plug c s) r
  | .right l c, s => .mul l (plug c s)

def clen : Ctx → ℕ
  | .hole => 0
  | .left c r => clen c + len r
  | .right l c => len l + clen c

def evalCtx {M : Type} [Mul M] (x : M) : Ctx → M → M
  | .hole, m => m
  | .left c r, m => evalCtx x c m * eval x r
  | .right l c, m => eval x l * evalCtx x c m

def pumpSeq (C : Ctx) (u : T) : ℕ → T
  | 0 => u
  | k + 1 => plug C (pumpSeq C u k)

def Pump {M : Type} [Mul M] (x : M) (t : T) : Prop :=
  ∃ D C u, C ≠ Ctx.hole ∧ t = plug D (plug C u) ∧ evalCtx x C (eval x u) = eval x u

lemma eval_mul {M : Type} [Mul M] (x : M) (a b : T) :
    eval x (FreeMagma.mul a b) = eval x a * eval x b := by
  show FreeMagma.lift (fun _ => x) (a * b) = _
  exact map_mul _ a b

lemma eval_plug {M : Type} [Mul M] (x : M) (c : Ctx) (s : T) :
    eval x (plug c s) = evalCtx x c (eval x s) := by
  induction c with
  | hole => rfl
  | left c r ih => rw [plug, eval_mul, ih]; rfl
  | right l c ih => rw [plug, eval_mul, ih]; rfl

lemma len_pos (t : T) : 1 ≤ len t := by
  induction t with
  | of v => simp [len]
  | mul a b iha ihb => simp only [len]; omega

lemma len_plug (c : Ctx) (s : T) : len (plug c s) = clen c + len s := by
  induction c with
  | hole => simp [plug, clen]
  | left c r ih => simp only [plug, len, clen, ih]; omega
  | right l c ih => simp only [plug, len, clen, ih]; omega

lemma fin_ht : ∀ H : ℕ, {t : T | ht t ≤ H}.Finite
  | 0 => by
    apply (Set.finite_singleton (FreeMagma.of ())).subset
    intro t ht0
    cases t with
    | of v => cases v; exact Set.mem_singleton_iff.2 rfl
    | mul a b => simp only [Set.mem_setOf_eq, ht] at ht0; omega
  | H + 1 => by
    apply ((Set.finite_singleton (FreeMagma.of ())).union
      (Set.Finite.image2 FreeMagma.mul (fin_ht H) (fin_ht H))).subset
    intro t ht0
    cases t with
    | of v => cases v; exact Or.inl rfl
    | mul a b =>
      simp only [Set.mem_setOf_eq, ht] at ht0
      have h := max_le_iff.1 (Nat.le_of_succ_le_succ ht0)
      exact Or.inr ⟨a, h.1, b, h.2, rfl⟩

lemma chain {M : Type} [Mul M] (x : M) (t : T) : ¬ Pump x t →
    ∃ l : List T, l.length = ht t + 1 ∧ (l.map (eval x)).Nodup ∧
      ∀ u ∈ l, ∃ E, t = plug E u := by
  induction t with
  | of v =>
    intro _
    refine ⟨[FreeMagma.of v], by simp [ht], by simp, ?_⟩
    intro u hu
    rw [List.mem_singleton] at hu
    exact ⟨Ctx.hole, by rw [hu]; rfl⟩
  | mul a b iha ihb =>
    intro hnp
    have hna : ¬ Pump x a := fun ⟨D, C, u, hC, he, hv⟩ =>
      hnp ⟨Ctx.left D b, C, u, hC, by rw [he]; rfl, hv⟩
    have hnb : ¬ Pump x b := fun ⟨D, C, u, hC, he, hv⟩ =>
      hnp ⟨Ctx.right a D, C, u, hC, by rw [he]; rfl, hv⟩
    rcases le_total (ht b) (ht a) with h | h
    · obtain ⟨l, hlen, hnd, hmem⟩ := iha hna
      refine ⟨FreeMagma.mul a b :: l, ?_, ?_, ?_⟩
      · simp only [List.length_cons, hlen, ht, max_eq_left h]
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, hnd⟩
        intro hin
        rw [List.mem_map] at hin
        obtain ⟨u, hu, hev⟩ := hin
        obtain ⟨E, hE⟩ := hmem u hu
        apply hnp
        refine ⟨Ctx.hole, Ctx.left E b, u, fun h => Ctx.noConfusion h, ?_, ?_⟩
        · show _ = FreeMagma.mul (plug E u) b
          rw [← hE]
        · show evalCtx x E (eval x u) * eval x b = eval x u
          rw [← eval_plug, ← hE, hev, eval_mul]
      · intro u hu
        rcases List.mem_cons.1 hu with hu | hu
        · exact ⟨Ctx.hole, by rw [hu]; rfl⟩
        · obtain ⟨E, hE⟩ := hmem u hu
          exact ⟨Ctx.left E b, by show _ = FreeMagma.mul (plug E u) b; rw [← hE]⟩
    · obtain ⟨l, hlen, hnd, hmem⟩ := ihb hnb
      refine ⟨FreeMagma.mul a b :: l, ?_, ?_, ?_⟩
      · simp only [List.length_cons, hlen, ht, max_eq_right h]
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, hnd⟩
        intro hin
        rw [List.mem_map] at hin
        obtain ⟨u, hu, hev⟩ := hin
        obtain ⟨E, hE⟩ := hmem u hu
        apply hnp
        refine ⟨Ctx.hole, Ctx.right a E, u, fun h => Ctx.noConfusion h, ?_, ?_⟩
        · show _ = FreeMagma.mul a (plug E u)
          rw [← hE]
        · show eval x a * evalCtx x E (eval x u) = eval x u
          rw [← eval_plug, ← hE, hev, eval_mul]
      · intro u hu
        rcases List.mem_cons.1 hu with hu | hu
        · exact ⟨Ctx.hole, by rw [hu]; rfl⟩
        · obtain ⟨E, hE⟩ := hmem u hu
          exact ⟨Ctx.right a E, by show _ = FreeMagma.mul a (plug E u); rw [← hE]⟩

lemma evalN (p : ℕ) (s : T) :
    eval (Multiplicative.ofAdd (1 : ZMod p)) s = Multiplicative.ofAdd ((len s : ℕ) : ZMod p) := by
  induction s with
  | of v => simp [len]; rfl
  | mul a b iha ihb =>
    rw [eval_mul, iha, ihb, len, ← ofAdd_add]
    push_cast
    rfl

end OMA.P_mo_488758

open OMA.P_mo_488758 in
theorem OMA.solution : type_of% @OMA.S_mo_488758.main := by
  intro M _ _ x m hS
  haveI := Fintype.ofFinite M
  have hfin := fin_ht (Fintype.card M)
  obtain ⟨t, htS, htH⟩ : ∃ t, eval x t = m ∧ ¬ ht t ≤ Fintype.card M := by
    by_contra hc
    push_neg at hc
    exact hS (hfin.subset fun t ht' => hc t ht')
  have hp : Pump x t := by
    by_contra hnp
    obtain ⟨l, hlen, hnd, -⟩ := chain x t hnp
    have := hnd.length_le_card
    rw [List.length_map] at this
    omega
  obtain ⟨D, C, u, hC, rfl, hv⟩ := hp
  have hw_eval : ∀ k, eval x (pumpSeq C u k) = eval x u := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [pumpSeq, eval_plug, ih, hv]
  have hw_len : ∀ k, len (pumpSeq C u k) = k * clen C + len u := by
    intro k
    induction k with
    | zero => simp [pumpSeq]
    | succ k ih => rw [pumpSeq, len_plug, ih]; ring
  have heval : ∀ k, eval x (plug D (pumpSeq C u k)) = m := by
    intro k
    rw [eval_plug, hw_eval, ← htS, eval_plug, eval_plug, hv]
  have hlenk : ∀ k, len (plug D (pumpSeq C u k)) = clen D + (k * clen C + len u) := by
    intro k
    rw [len_plug, hw_len]
  have hc1 : 1 ≤ clen C := by
    cases C with
    | hole => exact absurd rfl hC
    | left c r => have := len_pos r; simp only [clen]; omega
    | right l c => have := len_pos l; simp only [clen]; omega
  have inj : Function.Injective fun k => plug D (pumpSeq C u k) := by
    intro i j h
    have := congrArg len h
    simp only [hlenk] at this
    have h2 : i * clen C = j * clen C := by omega
    exact Nat.eq_of_mul_eq_mul_right hc1 h2
  obtain ⟨p, hpge, hpp⟩ := Nat.exists_infinite_primes (clen C + 1)
  haveI := Fact.mk hpp
  refine ⟨Multiplicative (ZMod p), inferInstanceAs (Finite (ZMod p)), inferInstance,
    Multiplicative.ofAdd 1, Multiplicative.ofAdd ((clen D + len u : ℕ) : ZMod p),
    Multiplicative.ofAdd ((clen D + clen C + len u : ℕ) : ZMod p), ?_, ?_, ?_⟩
  · intro h
    have h2 := Multiplicative.ofAdd.injective h
    push_cast at h2
    have hc0 : ((clen C : ℕ) : ZMod p) = 0 := by linear_combination (-1 : ZMod p) * h2
    have := congrArg ZMod.val hc0
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at this
    omega
  · apply Set.infinite_of_injective_forall_mem (f := fun k => plug D (pumpSeq C u (p * k)))
    · intro i j h
      exact Nat.eq_of_mul_eq_mul_left hpp.pos (inj h)
    · intro k
      refine ⟨heval _, ?_⟩
      show eval (Multiplicative.ofAdd (1 : ZMod p)) _ = _
      rw [evalN, hlenk]
      congr 1
      push_cast
      simp [ZMod.natCast_self]
  · apply Set.infinite_of_injective_forall_mem (f := fun k => plug D (pumpSeq C u (p * k + 1)))
    · intro i j h
      have := inj h
      exact Nat.eq_of_mul_eq_mul_left hpp.pos (by omega)
    · intro k
      refine ⟨heval _, ?_⟩
      show eval (Multiplicative.ofAdd (1 : ZMod p)) _ = _
      rw [evalN, hlenk]
      congr 1
      push_cast
      simp [ZMod.natCast_self]
      ring
