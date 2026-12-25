module

public import GITheory.Group.Wilson.Action.Binary.Middle

@[expose] public section

/-!
# Binary commutator identities for starting indices 1, 2, 3, 4, 5, 6
-/

namespace GI.Wilson.Binary

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

theorem row_1 (j : Fin 8) (h : 1 < j.val) : Check 1 (lift j) := by
  unfold Check
  fin_cases j <;> first | contradiction | (funext i; cases i <;> rfl)

theorem row_2 (j : Fin 8) (h : 2 < j.val) : Check 2 (lift j) := by
  unfold Check
  fin_cases j <;> first | contradiction | (funext i; cases i <;> rfl)

theorem row_3 (j : Fin 8) (h : 3 < j.val) : Check 3 (lift j) := by
  unfold Check
  fin_cases j <;> first | contradiction | (funext i; cases i <;> rfl)

theorem row_4 (j : Fin 8) (h : 4 < j.val) : Check 4 (lift j) := by
  unfold Check
  fin_cases j <;> first | contradiction | (funext i; cases i <;> rfl)

theorem row_5 (j : Fin 8) (h : 5 < j.val) : Check 5 (lift j) := by
  unfold Check
  fin_cases j <;> first | contradiction | (funext i; cases i <;> rfl)

theorem row_6 (j : Fin 8) (h : 6 < j.val) : Check 6 (lift j) := by
  unfold Check
  fin_cases j <;> first | contradiction | (funext i; cases i <;> rfl)

end GI.Wilson.Binary
