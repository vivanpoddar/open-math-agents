import OMAStatements.S_mo_338238
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_338238.main := by
  intro r v hs hr
  obtain ⟨a, b⟩ := v
  simp only at hs hr
  set s := a ^ 2 + b ^ 2 with hsdef
  have ht : 0 < r ^ 2 - a ^ 2 - b ^ 2 := by linarith
  set t := r ^ 2 - a ^ 2 - b ^ 2 with htdef
  have hss : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
  have hts : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hsp : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have htp : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  set k := Real.sqrt t / Real.sqrt s with hk
  have hk2 : k ^ 2 * s = t := by
    rw [hk, div_pow, hss, hts]; field_simp
  have hf : OMA.S_mo_338238.f r (a, b) = (k * (-b), k * a) := by
    simp [OMA.S_mo_338238.f, hk, hsdef, htdef]
  rw [hf]
  have hnorm : (k * -b) ^ 2 + (k * a) ^ 2 = t := by
    rw [← hk2, hsdef]; ring
  refine ⟨by ring, by rw [hnorm, htdef]; ring, ?_⟩
  -- second application
  have h2 : r ^ 2 - (k * -b) ^ 2 - (k * a) ^ 2 = s := by
    have : r ^ 2 - (k * -b) ^ 2 - (k * a) ^ 2 = r ^ 2 - ((k * -b) ^ 2 + (k * a) ^ 2) := by ring
    rw [this, hnorm, htdef, hsdef]; ring
  have hf2 : OMA.S_mo_338238.f r (k * -b, k * a) =
      (Real.sqrt s / Real.sqrt t * (-(k * a)), Real.sqrt s / Real.sqrt t * (k * -b)) := by
    simp only [OMA.S_mo_338238.f]
    rw [h2, hnorm]
  rw [hf2, hk]
  have hne1 : Real.sqrt s ≠ 0 := hsp.ne'
  have hne2 : Real.sqrt t ≠ 0 := htp.ne'
  ext <;> simp <;> field_simp
