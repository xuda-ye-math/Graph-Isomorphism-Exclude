module

public import Isomorphism.LogSquared.CoordinateRAM.PointGiven
public import Isomorphism.LogSquared.CoordinateRAM.PointJobs
public import Isomorphism.LogSquared.CoordinateRAM.PointFacts

@[expose] public section

/-! # Expose the actual row action and projected answer to the chart reader -/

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

open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart
open GI.FiniteAlgebra.Dispatch
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

section
variable (y : ChiefJob) (i : Index y) (q : LinePair y i)

abbrev port :=
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  Tape.returnPort y.D y.covers y.main (atRow y i) (slots y)
    scalarCoefficient tracePower (PreSource.suppliedRequests y.D y.covers y.main y.polar (dimension y) (slots y)) q

def observed :=
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  Tape.atlasReply y.D y.covers y.main (atRow y i) (slots y)
    scalarCoefficient tracePower (PreSource.suppliedRequests y.D y.covers y.main y.polar (dimension y) (slots y)) q


end

variable {y : α → ChiefJob} (h : ChartData Γ y)
    (r : ∀ i, Index (y i)) (hr : Num Γ (fun i => (r i).val))

include h hr in
theorem selected : PositionTape.Branch.Selected Γ (fun i => branch (y i) (r i)) :=
  (selection h r hr).positions

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
