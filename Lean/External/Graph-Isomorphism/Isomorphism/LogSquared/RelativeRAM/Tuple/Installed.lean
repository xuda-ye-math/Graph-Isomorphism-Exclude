module

public import Isomorphism.LogSquared.RelativeRAM.Tuple.Access

@[expose] public section
/-! # Replaying the table cells from the classification assumption alone -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeTuplePlay
open GI.LogSquared.Wide.Wire.TuplePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed


variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic GI.LogSquared.Wide.Wire.RelativePowerPlay
open GI.LogSquared.Wide.Wire.RelativeFactorPlay GI.LogSquared.Wide.Wire.RelativeRun
open GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
open GI.RAM.First.Quartic.Inflation GI.RAM.ShortRead

variable {main : GI.CFSG}

set_option maxHeartbeats 900000 in
theorem build (main : GI.CFSG) : RelativeCosetPlay.Build main RelativeClassPlay.Residual := by
  intro α Γ p y a b c d
  exact residual (v := fun i => diagram (p i) (y i) main (d i)) (RelativeCosetPlay.base main a b c d)
    (fun i => native (p i) (y i) main (d i))

theorem cells (main : GI.CFSG) (r : Rates) : CellRuns main r :=
  RelativeClassPlay.cells r (build main)

end GI.LogSquared.Wide.Wire.RelativeTuplePlay
end
