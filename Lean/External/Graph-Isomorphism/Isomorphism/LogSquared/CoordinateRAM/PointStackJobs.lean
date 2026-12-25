module

public import Isomorphism.LogSquared.CoordinateRAM.PointStackSchedule

@[expose] public section

/-! # Identify both bases at the chief job -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.LabelScheme
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical

namespace JobTape
open PointBoard PointBoard.BranchPlan GI.LogSquared.Positions.Mixed.Chart

def setup (y : ChiefJob) (r : Index y) (q : LinePair y r) :
    let _ := (schedule y r q).types
    StackRead.Setup (d := (schedule y r q).program) (work y r q) := by
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  exact Tape.scheduledSetup y.D y.covers y.main (atRow y r) (slots y) y.polar (dimension y) q

end JobTape
end GI.LogSquared.Wide.Wire.CoordinatePlay
end
