module

public import Integration.LogSquared.Polar
public import Integration.LogSquared.Selected
public import Isomorphism.LogSquared.CoordinateRAM.PointRankRender
public import Isomorphism.LogSquared.GraphRAM.Installed

@[expose] public section

/-! # Variable-rank coordinate recovery with the native cover theorems

The input is a displayed site of the enclosing program. The result
provides readable table sizes, permutations and cell words in that bit context.
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire
open GI.LogSquared.Models

theorem native_renders (main : GI.CFSG) : RecoveryPlay.Renders :=
  CoordinatePlay.StackRead.ProductRead.Query.renderClassified main native_covers native_polar

/-- The compiled representations supply the same renderer to both programs.
The only remaining service is the upstream bounded-width string routine. -/
theorem native_programs (main : GI.CFSG) {R : Lang.Program} {s : ℕ}
    (win : GI.Faithful.Window.HJ.Strings R s) :
    (∃ p a b, FullBound p a b ∧ LogSquared.Measured p a b) ∧ Explicit.Uniform :=
  LinearPlay.graph_and_explicit main native_covers native_polar win (native_renders main)

end GI.LogSquared.Wide.Wire
