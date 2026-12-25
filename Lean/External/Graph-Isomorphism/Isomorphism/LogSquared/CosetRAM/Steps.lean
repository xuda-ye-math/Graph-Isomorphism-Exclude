module

public import GIReduce.LogSquared.Tables.Fix

@[expose] public section

/-! # The ordered strict links of a subgroup chain -/

set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CosetPlay

structure Link (T : Type) [Group T] where
  low : Star.Node T
  high : Star.Node T
  le : low.group ≤ high.group

variable {T : Type} [Group T] {B : ℕ}

def links : {S : Star.Node T} → Star.Chain B S → List (Link T)
  | _, .full _ _ => []
  | _, .down (U := U) h _ up => ⟨_,U,h.le⟩ :: links up

end GI.LogSquared.Wide.Wire.CosetPlay
