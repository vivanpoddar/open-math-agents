import OMAStatements.S_mo_236203
import Mathlib

namespace OMA.P_mo_236203

open OMA.S_mo_236203

/-- Counting function of a predicate on `[1, t]`. -/
def C (P : ℕ → Prop) [DecidablePred P] (t : ℕ) : ℕ := ((Finset.Icc 1 t).filter P).card

theorem C_succ (P : ℕ → Prop) [DecidablePred P] (t : ℕ) :
    C P (t + 1) = C P t + if P (t + 1) then 1 else 0 := by
  unfold C
  have hI : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hI, Finset.filter_insert]
  have hn : t + 1 ∉ (Finset.Icc 1 t).filter P := by simp
  split_ifs with h
  · rw [Finset.card_insert_of_notMem hn]
  · rw [add_zero]

theorem C_mono (P : ℕ → Prop) [DecidablePred P] {t t' : ℕ} (h : t ≤ t') : C P t ≤ C P t' := by
  unfold C
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
  exact ⟨⟨hx.1.1, le_trans hx.1.2 h⟩, hx.2⟩

theorem C_strict (P : ℕ → Prop) [DecidablePred P] {y y' : ℕ} (hlt : y < y') (hP : P y') :
    C P y + 1 ≤ C P y' := by
  obtain ⟨m, rfl⟩ : ∃ m, y' = m + 1 := ⟨y' - 1, by omega⟩
  rw [C_succ, if_pos hP]
  have := C_mono P (show y ≤ m by omega)
  omega

theorem C_uniq (P : ℕ → Prop) [DecidablePred P] {y y' : ℕ} (hP : P y) (hP' : P y')
    (h : C P y = C P y') : y = y' := by
  rcases lt_trichotomy y y' with hl | he | hg
  · have := C_strict P hl hP'; omega
  · exact he
  · have := C_strict P hg hP; omega

theorem C_exists (P : ℕ → Prop) [DecidablePred P] : ∀ t j : ℕ, 1 ≤ j → j ≤ C P t →
    ∃ y, 1 ≤ y ∧ y ≤ t ∧ P y ∧ C P y = j := by
  intro t
  induction t with
  | zero => intro j hj hle; simp [C] at hle; omega
  | succ t ih =>
    intro j hj hle
    by_cases hjt : j ≤ C P t
    · obtain ⟨y, h1, h2, h3, h4⟩ := ih j hj hjt
      exact ⟨y, h1, by omega, h3, h4⟩
    · rw [C_succ] at hle
      split_ifs at hle with hP
      · refine ⟨t + 1, by omega, le_refl _, hP, ?_⟩
        rw [C_succ, if_pos hP]; omega
      · omega

theorem C_pos (P : ℕ → Prop) [DecidablePred P] {y : ℕ} (hy : 1 ≤ y) (hP : P y) : 1 ≤ C P y := by
  obtain ⟨m, rfl⟩ : ∃ m, y = m + 1 := ⟨y - 1, by omega⟩
  rw [C_succ, if_pos hP]; omega

theorem Pos_eq (f : ℕ → ℕ) (y : ℕ) : Pos f y = C (fun x => f x = f y) y := rfl

/-- The `l+1`-level count is at most the `l`-level count, minus one at a time of level `l`. -/
theorem level_step (f : ℕ → ℕ) (l t : ℕ) (hl : 1 ≤ l) :
    C (fun x => Pos f x = l + 1) t + (if 1 ≤ t ∧ Pos f t = l then 1 else 0) ≤
      C (fun x => Pos f x = l) t := by
  classical
  set S1 := (Finset.Icc 1 t).filter (fun x => Pos f x = l + 1) with hS1
  set S0 := (Finset.Icc 1 t).filter (fun x => Pos f x = l) with hS0
  -- φ(x): the l-th occurrence of the value f x
  have hex : ∀ x ∈ S1, ∃ y, 1 ≤ y ∧ y ≤ x ∧ f y = f x ∧ C (fun z => f z = f x) y = l := by
    intro x hx
    simp only [hS1, Finset.mem_filter, Finset.mem_Icc] at hx
    obtain ⟨y, h1, h2, h3, h4⟩ := C_exists (fun z => f z = f x) x l hl (by rw [← Pos_eq, hx.2]; omega)
    exact ⟨y, h1, h2, h3, h4⟩
  choose! φ hφ using hex
  have hφS : ∀ x ∈ S1, φ x ∈ S0 ∧ φ x < x := by
    intro x hx
    obtain ⟨h1, h2, h3, h4⟩ := hφ x hx
    have hx' := hx
    simp only [hS1, Finset.mem_filter, Finset.mem_Icc] at hx'
    have hPos : Pos f (φ x) = l := by
      rw [Pos_eq, h3]; exact h4
    have hne : φ x ≠ x := by
      intro he; rw [he] at hPos; omega
    refine ⟨?_, by omega⟩
    simp only [hS0, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨h1, by omega⟩, hPos⟩
  have hinj : Set.InjOn φ S1 := by
    intro x hx x' hx' he
    obtain ⟨-, -, h3, h4⟩ := hφ x hx
    obtain ⟨-, -, h3', h4'⟩ := hφ x' hx'
    have hf : f x = f x' := by rw [← h3, he, h3']
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, hS1, Finset.mem_Icc] at hx hx'
    have e1 : C (fun z => f z = f x) x = l + 1 := by rw [← Pos_eq]; exact hx.2
    have e2 : C (fun z => f z = f x) x' = l + 1 := by
      have := hx'.2; rw [Pos_eq, ← hf] at this; exact this
    exact C_uniq (fun z => f z = f x) rfl hf.symm (by rw [e1, e2])
  have himg : S1.image φ ⊆ S0 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact (hφS x hx).1
  have hcard : S1.card = (S1.image φ).card := (Finset.card_image_of_injOn hinj).symm
  show S1.card + _ ≤ S0.card
  split_ifs with ht
  · have hnot : t ∉ S1.image φ := by
      intro hm
      obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 hm
      have := (hφS x hx).2
      have hxt : x ≤ t := by
        simp only [hS1, Finset.mem_filter, Finset.mem_Icc] at hx; omega
      omega
    have htS0 : t ∈ S0 := by
      simp only [hS0, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨ht.1, le_refl _⟩, ht.2⟩
    have : insert t (S1.image φ) ⊆ S0 := Finset.insert_subset htS0 himg
    have := Finset.card_le_card this
    rw [Finset.card_insert_of_notMem hnot] at this
    omega
  · have := Finset.card_le_card himg
    omega

theorem level_mono (f : ℕ → ℕ) (t : ℕ) : ∀ l l', 1 ≤ l → l ≤ l' →
    C (fun x => Pos f x = l') t ≤ C (fun x => Pos f x = l) t := by
  intro l l' hl hll'
  induction l', hll' using Nat.le_induction with
  | base => exact le_refl _
  | succ m hm ih =>
    have := level_step f m t (by omega)
    omega

end OMA.P_mo_236203

open OMA.S_mo_236203 OMA.P_mo_236203 in
theorem OMA.solution : type_of% @OMA.S_mo_236203.main := by
  intro f n hn
  classical
  have hk1 : 1 ≤ Pos f n := C_pos (fun x => f x = f n) hn rfl
  have hj1 : 1 ≤ C (fun x => Pos f x = Pos f n) n := C_pos (fun x => Pos f x = Pos f n) hn rfl
  have hPP : ∀ y, Pos (Pos f) y = C (fun x => Pos f x = Pos f y) y := fun y => rfl
  show ((Finset.Icc 1 n).filter (fun x => Pos (Pos f) x = Pos (Pos f) n)).card = Pos f n
  have hS : ((Finset.Icc 1 n).filter (fun x => Pos (Pos f) x = Pos (Pos f) n)).card =
      (Finset.Icc 1 (Pos f n)).card := by
    apply Finset.card_bij (fun y _ => Pos f y)
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_Icc] at hy
      obtain ⟨⟨hy1, hyn⟩, hyj⟩ := hy
      rw [hPP, hPP] at hyj
      have hgy1 : 1 ≤ Pos f y := C_pos (fun x => f x = f y) hy1 rfl
      refine Finset.mem_Icc.2 ⟨hgy1, ?_⟩
      by_contra hgt
      have a1 := C_mono (fun x => Pos f x = Pos f y) hyn
      have a2 := level_mono f n (Pos f n + 1) (Pos f y) (by omega) (by omega)
      have a3 := level_step f (Pos f n) n hk1
      rw [if_pos ⟨hn, rfl⟩] at a3
      omega
    · intro y hy y' hy' he
      simp only [Finset.mem_filter, Finset.mem_Icc] at hy hy'
      have e1 := hy.2
      have e2 := hy'.2
      rw [hPP] at e1 e2
      have e3 := e1.trans e2.symm
      rw [he] at e3
      exact C_uniq (fun x => Pos f x = Pos f y') he rfl e3
    · intro l hl
      rw [Finset.mem_Icc] at hl
      have a1 := level_mono f n l (Pos f n) hl.1 hl.2
      obtain ⟨y, h1, h2, h3, h4⟩ := C_exists (fun x => Pos f x = l) n
        (C (fun x => Pos f x = Pos f n) n) hj1 a1
      refine ⟨y, ?_, h3⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨h1, h2⟩, ?_⟩
      rw [hPP, hPP]
      rw [h3]; exact h4
  rw [hS, Nat.card_Icc]
  omega
