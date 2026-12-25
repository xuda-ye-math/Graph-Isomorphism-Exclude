module

public import Isomorphism.LogSquared.TupleRAM.Access

@[expose] public section
/-! # Replaying the table cells from the classification assumption alone -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TuplePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed


variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic GI.LogSquared.Wide.Wire.PowerPlay
open GI.LogSquared.Wide.Wire.FactorPlay GI.LogSquared.Wide.Wire.TablesRun
open GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
open GI.RAM.First.Quartic.Inflation GI.RAM.ShortRead

variable {main : GI.CFSG}

set_option maxHeartbeats 900000 in
theorem build (main : GI.CFSG) : CosetPlay.Build main ClassPlay.Residual := by
  intro α Γ p y a b c d
  exact residual (v := fun i => diagram (p i) (y i) main (d i)) (CosetPlay.base main a b c d)
    (fun i => native (p i) (y i) main (d i))

theorem cells (main : GI.CFSG) (r : Rates) : CellRuns main r :=
  ClassPlay.cells r (build main)

end GI.LogSquared.Wide.Wire.TuplePlay
end
