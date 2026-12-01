import OMAStatements.S_mo_40600
import Mathlib

open OMA.S_mo_40600

namespace OMA.P_mo_40600

def tbl : Vertex → Vertex → Bool := ![
    ![true, true, true, true, true, true, true, true, true, true],
    ![false, true, false, false, false, false, false, false, false, false],
    ![false, true, true, true, true, false, true, true, true, false],
    ![false, true, false, true, false, false, false, true, true, false],
    ![false, true, false, false, true, false, true, false, true, false],
    ![false, true, false, false, false, true, true, true, false, false],
    ![false, true, false, false, false, false, true, false, false, false],
    ![false, true, false, false, false, false, false, true, false, false],
    ![false, true, false, false, false, false, false, false, true, false],
    ![false, true, false, true, false, true, true, true, true, true]]

def rk : Vertex → ℕ := ![0, 4, 1, 2, 2, 2, 3, 3, 3, 1]

end OMA.P_mo_40600

open OMA.P_mo_40600 in
theorem OMA.solution : type_of% @OMA.S_mo_40600.main := by
  refine ⟨tbl, rk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact ⟨9, 2, by decide +kernel⟩
