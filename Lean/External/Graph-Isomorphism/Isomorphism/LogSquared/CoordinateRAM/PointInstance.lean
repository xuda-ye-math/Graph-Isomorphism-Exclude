module

public import Isomorphism.LogSquared.CoordinateRAM.PointWire

@[expose] public section

/-! # Instantiate both ordered generator views and the projection on one input -/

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

def lineWord (y : ChiefJob) (i : Index y) (q : LinePair y i) :=
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  Tape.lineOutput y.D y.covers y.main (atRow y i) (slots y) scalarCoefficient tracePower
    (PreSource.suppliedRequests y.D y.covers y.main y.polar (dimension y) (slots y)) q y.act

theorem facts (y : ChiefJob) (i : Index y) (q : LinePair y i) :
    BranchFacts (branch y i) (port y i q) (cutRows y i) (observed y i q)
      (lineWord y i q) := by
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  have w := Tape.portFacts y.D y.covers y.main (atRow y i) (slots y) scalarCoefficient tracePower
    (PreSource.suppliedRequests y.D y.covers y.main y.polar (dimension y) (slots y))
    q y.act y.view
  exact w

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
