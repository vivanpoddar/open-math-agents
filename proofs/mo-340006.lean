import OMAStatements.S_mo_340006
import Mathlib

namespace OMA.P_mo_340006

open OMA.S_mo_340006

theorem norm_dvd {p : ℕ} [Fact p.Prime] (v : ZMod p) (hv : v ^ 2 + v + 1 = 0) (x y : ℤ)
    (h : v * (x : ZMod p) + (y : ZMod p) = 0) : (p : ℤ) ∣ x ^ 2 - x * y + y ^ 2 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have hy : (y : ZMod p) = -v * x := by linear_combination h
  rw [hy]
  linear_combination (x : ZMod p) ^ 2 * hv

theorem det_dvd {p : ℕ} [Fact p.Prime] (v : ZMod p) (x1 y1 x2 y2 : ℤ)
    (h1 : v * (x1 : ZMod p) + (y1 : ZMod p) = 0) (h2 : v * (x2 : ZMod p) + (y2 : ZMod p) = 0) :
    (p : ℤ) ∣ x1 * y2 - y1 * x2 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have e1 : (y1 : ZMod p) = -v * x1 := by linear_combination h1
  have e2 : (y2 : ZMod p) = -v * x2 := by linear_combination h2
  rw [e1, e2]
  ring

theorem core {p : ℕ} [Fact p.Prime] (v : ZMod p) (hv : v ^ 2 + v + 1 = 0) (m : ℤ)
    (hm : m ^ 2 < p) (x1 y1 x2 y2 : ℤ) (hx1 : 0 < x1) (hx2 : 0 < x2) (hsx : x1 + x2 ≤ m - 1)
    (hy1 : |y1| ≤ m - 1) (hy2 : |y2| ≤ m - 1) (hsy : |y1 + y2| ≤ m - 1)
    (h1 : v * (x1 : ZMod p) + (y1 : ZMod p) = 0) (h2 : v * (x2 : ZMod p) + (y2 : ZMod p) = 0) :
    False := by
  have hp : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hm1 : 0 ≤ m - 1 := by linarith
  have hy1' := abs_le.1 hy1
  have hy2' := abs_le.1 hy2
  have hsy' := abs_le.1 hsy
  have hmm : (m - 1) ^ 2 < (p : ℤ) := by
    have e : (m - 1) ^ 2 = m ^ 2 - 2 * m + 1 := by ring
    linarith
  have Mpos : ∀ x y : ℤ, 0 < x → 0 < x ^ 2 - x * y + y ^ 2 := by
    intro x y hx
    have e : 2 * (x ^ 2 - x * y + y ^ 2) = x ^ 2 + y ^ 2 + (x - y) ^ 2 := by ring
    have := pow_pos hx 2
    have := sq_nonneg y
    have := sq_nonneg (x - y)
    linarith
  have hM1 : (p : ℤ) ≤ x1 ^ 2 - x1 * y1 + y1 ^ 2 :=
    Int.le_of_dvd (Mpos x1 y1 hx1) (norm_dvd v hv x1 y1 h1)
  have hM2 : (p : ℤ) ≤ x2 ^ 2 - x2 * y2 + y2 ^ 2 :=
    Int.le_of_dvd (Mpos x2 y2 hx2) (norm_dvd v hv x2 y2 h2)
  have hyneg : ∀ x y : ℤ, 0 < x → x ≤ m - 1 → y ≤ m - 1 → (p : ℤ) ≤ x ^ 2 - x * y + y ^ 2 →
      y < 0 := by
    intro x y hx hxm hym hM
    by_contra hneg
    push_neg at hneg
    rcases le_total x y with hxy | hxy
    · have e1 : 0 ≤ x * (y - x) := mul_nonneg hx.le (by linarith)
      have e2 : y ^ 2 ≤ (m - 1) ^ 2 := pow_le_pow_left₀ hneg hym 2
      have e3 : x ^ 2 - x * y + y ^ 2 = y ^ 2 - x * (y - x) := by ring
      linarith
    · have e1 : 0 ≤ y * (x - y) := mul_nonneg hneg (by linarith)
      have e2 : x ^ 2 ≤ (m - 1) ^ 2 := pow_le_pow_left₀ hx.le hxm 2
      have e3 : x ^ 2 - x * y + y ^ 2 = x ^ 2 - y * (x - y) := by ring
      linarith
  have hy1n : y1 < 0 := hyneg x1 y1 hx1 (by linarith) hy1'.2 hM1
  have hy2n : y2 < 0 := hyneg x2 y2 hx2 (by linarith) hy2'.2 hM2
  have b1 : x1 * (-y2) ≤ (m - 1) * (m - 1) := mul_le_mul (by linarith) (by linarith) (by linarith) hm1
  have b2 : x2 * (-y1) ≤ (m - 1) * (m - 1) := mul_le_mul (by linarith) (by linarith) (by linarith) hm1
  have p1 : 0 < x1 * (-y2) := mul_pos hx1 (by linarith)
  have p2 : 0 < x2 * (-y1) := mul_pos hx2 (by linarith)
  have p3 : 0 < x1 * x2 := mul_pos hx1 hx2
  have p4 : 0 < (-y1) * (-y2) := mul_pos (by linarith) (by linarith)
  have esq : (m - 1) ^ 2 = (m - 1) * (m - 1) := by ring
  have hdet : x1 * y2 - y1 * x2 = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd (det_dvd v x1 y1 x2 y2 h1 h2)
    have e : x1 * y2 - y1 * x2 = x2 * (-y1) - x1 * (-y2) := by ring
    rw [abs_lt, e]
    constructor <;> linarith
  have eB : 2 * x1 * x2 - x1 * y2 - y1 * x2 + 2 * y1 * y2 =
      2 * (x1 * x2) + x1 * (-y2) + x2 * (-y1) + 2 * ((-y1) * (-y2)) := by ring
  have hB : 0 < 2 * x1 * x2 - x1 * y2 - y1 * x2 + 2 * y1 * y2 := by rw [eB]; linarith
  have hid : (2 * x1 * x2 - x1 * y2 - y1 * x2 + 2 * y1 * y2) ^ 2 + 3 * (x1 * y2 - y1 * x2) ^ 2 =
      4 * ((x1 ^ 2 - x1 * y1 + y1 ^ 2) * (x2 ^ 2 - x2 * y2 + y2 ^ 2)) := by ring
  rw [hdet] at hid
  have hMM : (p : ℤ) * p ≤ (x1 ^ 2 - x1 * y1 + y1 ^ 2) * (x2 ^ 2 - x2 * y2 + y2 ^ 2) :=
    mul_le_mul hM1 hM2 hp.le (by linarith)
  have hBp : 2 * (p : ℤ) ≤ 2 * x1 * x2 - x1 * y2 - y1 * x2 + 2 * y1 * y2 := by
    by_contra hlt
    push_neg at hlt
    have hsq : (2 * x1 * x2 - x1 * y2 - y1 * x2 + 2 * y1 * y2) ^ 2 < (2 * (p : ℤ)) ^ 2 :=
      pow_lt_pow_left₀ hlt hB.le two_ne_zero
    have e2 : (2 * (p : ℤ)) ^ 2 = 4 * ((p : ℤ) * p) := by ring
    have e3 : (3 : ℤ) * 0 ^ 2 = 0 := by norm_num
    linarith
  have hsum : (x1 + x2) ^ 2 - (x1 + x2) * (y1 + y2) + (y1 + y2) ^ 2 =
      (x1 ^ 2 - x1 * y1 + y1 ^ 2) + (x2 ^ 2 - x2 * y2 + y2 ^ 2) +
        (2 * x1 * x2 - x1 * y2 - y1 * x2 + 2 * y1 * y2) := by ring
  have c1 : (x1 + x2) * (x1 + x2) ≤ (m - 1) * (m - 1) :=
    mul_le_mul hsx hsx (by linarith) hm1
  have c2 : (-(y1 + y2)) * (-(y1 + y2)) ≤ (m - 1) * (m - 1) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) hm1
  have c3 : (x1 + x2) * (-(y1 + y2)) ≤ (m - 1) * (m - 1) :=
    mul_le_mul hsx (by linarith) (by linarith) hm1
  have e4 : (x1 + x2) ^ 2 - (x1 + x2) * (y1 + y2) + (y1 + y2) ^ 2 =
      (x1 + x2) * (x1 + x2) + (x1 + x2) * (-(y1 + y2)) + (-(y1 + y2)) * (-(y1 + y2)) := by ring
  linarith

theorem sorted {p : ℕ} [Fact p.Prime] (v : ZMod p) (hv : v ^ 2 + v + 1 = 0) (m : ℕ)
    (hm : m ^ 2 < p) (P Q R : Fin m × Fin m) (hPQ : value v P = value v Q)
    (hQR : value v Q = value v R) (h1 : P.1.val < Q.1.val) (h2 : Q.1.val < R.1.val) : False := by
  have hm' : (m : ℤ) ^ 2 < p := by exact_mod_cast hm
  have hR1 := R.1.isLt
  have hP2 := P.2.isLt
  have hQ2 := Q.2.isLt
  have hR2 := R.2.isLt
  apply core v hv m hm' ((Q.1.val : ℤ) - P.1.val) ((Q.2.val : ℤ) - P.2.val)
    ((R.1.val : ℤ) - Q.1.val) ((R.2.val : ℤ) - Q.2.val)
  · omega
  · omega
  · omega
  · rw [abs_le]; constructor <;> omega
  · rw [abs_le]; constructor <;> omega
  · rw [abs_le]; constructor <;> omega
  · unfold value at hPQ
    push_cast
    linear_combination -hPQ
  · unfold value at hQR
    push_cast
    linear_combination -hQR

theorem fst_ne {p : ℕ} [Fact p.Prime] (v : ZMod p) (m : ℕ) (hm : m ^ 2 < p)
    (a b : Fin m × Fin m) (hab : value v a = value v b) (hne : a ≠ b) : a.1.val ≠ b.1.val := by
  intro h1
  apply hne
  have h1' : a.1 = b.1 := Fin.ext h1
  have hval : ((a.2.val : ℤ) : ZMod p) = ((b.2.val : ℤ) : ZMod p) := by
    unfold value at hab
    rw [h1'] at hab
    push_cast
    linear_combination hab
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hval
  have hp : m < p := by nlinarith [a.1.isLt]
  have ha2 := a.2.isLt
  have hb2 := b.2.isLt
  have h0 := Int.eq_zero_of_abs_lt_dvd hval (by rw [abs_lt]; constructor <;> omega)
  have h2 : a.2 = b.2 := Fin.ext (by omega)
  exact Prod.ext h1' h2

end OMA.P_mo_340006

open OMA.S_mo_340006 OMA.P_mo_340006 in
theorem OMA.solution : type_of% @OMA.S_mo_340006.main := by
  intro p _ v hv0
  constructor
  · intro A
    unfold pairSums
    rw [show A.card ^ 2 = (A ×ˢ A).card by rw [Finset.card_product, sq], Finset.card_image_iff]
    constructor
    · intro hinj a ha b hb c hc d hd hac heq
      have hmem1 : ((a, b) : ZMod p × ZMod p) ∈ ((A ×ˢ A : Finset (ZMod p × ZMod p)) : Set _) :=
        Finset.mem_coe.2 (Finset.mem_product.2 ⟨ha, hb⟩)
      have hmem2 : ((c, d) : ZMod p × ZMod p) ∈ ((A ×ˢ A : Finset (ZMod p × ZMod p)) : Set _) :=
        Finset.mem_coe.2 (Finset.mem_product.2 ⟨hc, hd⟩)
      have := @hinj (a, b) hmem1 (c, d) hmem2 (by show v * a + b = v * c + d; linear_combination heq)
      exact hac (Prod.ext_iff.1 this).1
    · rintro h ⟨a, b⟩ hab ⟨c, d⟩ hcd heq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hab hcd
      simp only at heq
      by_cases hac : a = c
      · subst hac
        have : b = d := by linear_combination heq
        rw [this]
      · exact absurd (by linear_combination heq) (h a hab.1 b hab.2 c hcd.1 d hcd.2 hac)
  · intro hv3 hv1 m hm0 hmp
    have hv : v ^ 2 + v + 1 = 0 := by
      have h : (v - 1) * (v ^ 2 + v + 1) = 0 := by linear_combination hv3
      rcases mul_eq_zero.1 h with h | h
      · exact absurd (sub_eq_zero.1 h) hv1
      · exact h
    refine ⟨?_, ?_, ?_⟩
    · have hcard : (Finset.univ : Finset (Fin m × Fin m)).card = m ^ 2 := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
      rw [← hcard]
      unfold intervalSums
      apply Finset.card_le_mul_card_image
      intro w _
      by_contra hlt
      push_neg at hlt
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 hlt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
      have eab : value v a = value v b := ha.trans hb.symm
      have eac : value v a = value v c := ha.trans hc.symm
      have ebc : value v b = value v c := hb.trans hc.symm
      have n1 := fst_ne v m hmp a b eab hab
      have n2 := fst_ne v m hmp a c eac hac
      have n3 := fst_ne v m hmp b c ebc hbc
      rcases lt_or_gt_of_ne n1 with h1 | h1 <;> rcases lt_or_gt_of_ne n2 with h2 | h2 <;>
        rcases lt_or_gt_of_ne n3 with h3 | h3
      · exact sorted v hv m hmp a b c eab ebc h1 h3
      · exact sorted v hv m hmp a c b eac ebc.symm h2 h3
      · omega
      · exact sorted v hv m hmp c a b eac.symm eab h2 h1
      · exact sorted v hv m hmp b a c eab.symm eac h1 h2
      · omega
      · exact sorted v hv m hmp b c a ebc eac.symm h3 h2
      · exact sorted v hv m hmp c b a ebc.symm eab.symm h3 h1
    · intro h3
      have hcard : (Finset.univ : Finset (Fin m × Fin m)).card = m ^ 2 := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
      unfold intervalSums
      rw [Finset.card_image_of_injective _ ?_, hcard]
      intro a b hab
      have hval : v * (((a.1.val : ℤ) - b.1.val : ℤ) : ZMod p) +
          (((a.2.val : ℤ) - b.2.val : ℤ) : ZMod p) = 0 := by
        unfold value at hab
        push_cast
        linear_combination hab
      have hd := norm_dvd v hv _ _ hval
      have ha1 := a.1.isLt
      have hb1 := b.1.isLt
      have ha2 := a.2.isLt
      have hb2 := b.2.isLt
      have h3' : 3 * ((m : ℤ) - 1) ^ 2 < p := by
        have : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
        rw [← this]
        exact_mod_cast h3
      set x : ℤ := (a.1.val : ℤ) - b.1.val with hx
      set y : ℤ := (a.2.val : ℤ) - b.2.val with hy
      have hxb : |x| ≤ (m : ℤ) - 1 := by rw [abs_le]; constructor <;> omega
      have hyb : |y| ≤ (m : ℤ) - 1 := by rw [abs_le]; constructor <;> omega
      have hxb' := abs_le.1 hxb
      have hyb' := abs_le.1 hyb
      have hM0 : 0 ≤ x ^ 2 - x * y + y ^ 2 := by
        have e : 2 * (x ^ 2 - x * y + y ^ 2) = x ^ 2 + y ^ 2 + (x - y) ^ 2 := by ring
        have := sq_nonneg x
        have := sq_nonneg y
        have := sq_nonneg (x - y)
        linarith
      have hMlt : x ^ 2 - x * y + y ^ 2 < p := by
        have ex : x ^ 2 ≤ ((m : ℤ) - 1) ^ 2 := sq_le_sq' hxb'.1 hxb'.2
        have ey : y ^ 2 ≤ ((m : ℤ) - 1) ^ 2 := sq_le_sq' hyb'.1 hyb'.2
        have exy : |x * y| ≤ ((m : ℤ) - 1) * ((m : ℤ) - 1) := by
          rw [abs_mul]; exact mul_le_mul hxb hyb (abs_nonneg _) (by linarith)
        have e5 := neg_abs_le (x * y)
        have e6 : ((m : ℤ) - 1) ^ 2 = ((m : ℤ) - 1) * ((m : ℤ) - 1) := by ring
        linarith
      have hM : x ^ 2 - x * y + y ^ 2 = 0 := by
        rcases hd with ⟨k, hk⟩
        have hk0 : 0 ≤ k := by
          by_contra hk'; push_neg at hk'
          have : (p : ℤ) * k < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast (Fact.out : p.Prime).pos) hk'
          linarith
        have hk1 : k < 1 := by
          by_contra hk'; push_neg at hk'
          have : (p : ℤ) ≤ p * k := le_mul_of_one_le_right (by positivity) hk'
          linarith
        have : k = 0 := by omega
        rw [hk, this, mul_zero]
      have h4 : (2 * x - y) ^ 2 + 3 * y ^ 2 = 4 * (x ^ 2 - x * y + y ^ 2) := by ring
      have hy2 : y ^ 2 = 0 := by
        have := sq_nonneg (2 * x - y)
        have := sq_nonneg y
        linarith
      have hy0 : y = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 hy2
      have hx0 : x = 0 := by
        rw [hy0] at hM
        have hx2 : x ^ 2 = 0 := by linarith
        exact pow_eq_zero_iff (two_ne_zero) |>.1 hx2
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · have hsub : tripleSums p m v ⊆
          ((Finset.Icc (-((m : ℤ) - 1)) ((m : ℤ) - 1)) ×ˢ (Finset.Icc (-((m : ℤ) - 1)) ((m : ℤ) - 1))).image
            (fun z : ℤ × ℤ => v * (z.1 : ZMod p) + (z.2 : ZMod p)) := by
        intro w hw
        unfold tripleSums at hw
        rw [Finset.mem_image] at hw ⊢
        obtain ⟨⟨a1, a2, a3⟩, -, rfl⟩ := hw
        have h1 := a1.isLt
        have h2 := a2.isLt
        have h3 := a3.isLt
        refine ⟨((a2.val : ℤ) - a1.val, (a3.val : ℤ) - a1.val), ?_, ?_⟩
        · simp only [Finset.mem_product, Finset.mem_Icc]
          omega
        · push_cast
          linear_combination (-(a1.val : ZMod p)) * hv
      calc (tripleSums p m v).card
          ≤ (((Finset.Icc (-((m : ℤ) - 1)) ((m : ℤ) - 1)) ×ˢ
              (Finset.Icc (-((m : ℤ) - 1)) ((m : ℤ) - 1))).image
              (fun z : ℤ × ℤ => v * (z.1 : ZMod p) + (z.2 : ZMod p))).card :=
            Finset.card_le_card hsub
        _ ≤ ((Finset.Icc (-((m : ℤ) - 1)) ((m : ℤ) - 1)) ×ˢ
              (Finset.Icc (-((m : ℤ) - 1)) ((m : ℤ) - 1))).card := Finset.card_image_le
        _ = (2 * m - 1) ^ 2 := by
          rw [Finset.card_product, Int.card_Icc, sq]
          congr 1 <;> omega
