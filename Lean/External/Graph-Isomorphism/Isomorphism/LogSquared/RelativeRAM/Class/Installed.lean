module

public import Isomorphism.LogSquared.RelativeRAM.Class.Reduce
public import Isomorphism.LogSquared.RelativeRAM.Bundle.Installed

@[expose] public section

/-! # The sole remaining refinement case for the genuine table replay -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeClassPlay
open GI.LogSquared.Wide.Wire.ClassPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Star.ShortBase

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic GI.LogSquared.Wide.Wire.RelativePowerPlay
open GI.LogSquared.Wide.Wire.RelativeFactorPlay GI.LogSquared.Wide.Wire.RelativeRun
open GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
open GI.RAM.First.Quartic.Inflation GI.RAM.ShortRead

variable {main : GI.CFSG}

theorem build (h : RelativeCosetPlay.Build main Residual) :
    RelativeCosetPlay.Build main RelativeCosetPlay.Refinements := by
  intro α Γ p y a b c d
  exact refinements (RelativeCosetPlay.base main a b c d)
    (fun i => native (p i) (y i) main (d i)) (h a b c d)

theorem cells (r : Rates) (h : RelativeCosetPlay.Build main Residual) : CellRuns main r :=
  RelativeBundlePlay.cell_runs r (build h)

end GI.LogSquared.Wide.Wire.RelativeClassPlay
end
