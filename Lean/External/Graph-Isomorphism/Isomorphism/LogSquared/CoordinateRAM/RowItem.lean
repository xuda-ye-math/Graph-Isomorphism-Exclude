module

public import Isomorphism.LogSquared.CoordinateRAM.RowMerge
public import GIReduce.LogSquared.Coordinates.RowAnswers

@[expose] public section

/-! # Identify the branch reply actually used by the chief solver -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Position.Batches GI.Vector.Source
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule

open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart
open GI.Vector.Affine.Frame.Coordinate
open GI.FiniteAlgebra.Dispatch

variable (y : ChiefJob) (i : Index y)

abbrev branchAct := (rowAct y i).comp (Native.cut y.D y.covers y.main (atRow y i)).subtype

abbrev rowItem (q : y.N.VectorPair) :=
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  PreSource.single y.D y.covers y.main (atRow y i) (slots y) (dimension y)
    scalarCoefficient tracePower
    (PreSource.suppliedRequests y.D y.covers y.main y.polar (dimension y) (slots y)) q

abbrev rowPiece (q : y.N.VectorPair) :=
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  PreSource.piece y.D y.covers y.main (atRow y i) (slots y) (dimension y)
    scalarCoefficient tracePower
    (PreSource.suppliedRequests y.D y.covers y.main y.polar (dimension y) (slots y)) q

theorem fixedReply (q : y.N.VectorPair) :
    fixed y q i = GI.GeneratorCoset.merge ((rowReps y i).map (rowPiece y i q)) := by
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  exact PreSource.fixed_eq y.D y.covers y.main (atRow y i) (slots y) (dimension y)
    scalarCoefficient tracePower traceCoefficient_pos
    (PreSource.suppliedRequests y.D y.covers y.main y.polar (dimension y) (slots y)) q

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
