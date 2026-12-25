module

public import Isomorphism.LogSquared.ClassRAM.Reduce
public import Isomorphism.LogSquared.BundleRAM.Installed

@[expose] public section

/-! # The sole remaining refinement case for the genuine table replay -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ClassPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Star.ShortBase

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic GI.LogSquared.Wide.Wire.PowerPlay
open GI.LogSquared.Wide.Wire.FactorPlay GI.LogSquared.Wide.Wire.TablesRun
open GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
open GI.RAM.First.Quartic.Inflation GI.RAM.ShortRead

variable {main : GI.CFSG}

theorem build (h : CosetPlay.Build main Residual) :
    CosetPlay.Build main CosetPlay.Refinements := by
  intro α Γ p y a b c d
  exact refinements (CosetPlay.base main a b c d)
    (fun i => native (p i) (y i) main (d i)) (h a b c d)

theorem cells (r : Rates) (h : CosetPlay.Build main Residual) : CellRuns main r :=
  BundlePlay.cell_runs r (build h)

end GI.LogSquared.Wide.Wire.ClassPlay
end
