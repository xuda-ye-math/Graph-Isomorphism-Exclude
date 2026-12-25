module

public import GITheory.Group.Wilson.Action.Binary.Middle

@[expose] public section

/-!
# Binary commutator identities for starting indices 0
-/

namespace GI.Wilson.Binary

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

theorem row_0 (j : Fin 8) (h : 0 < j.val) : Check 0 (lift j) := by
  unfold Check
  fin_cases j <;> first | contradiction | (funext i; cases i <;> rfl)

end GI.Wilson.Binary
