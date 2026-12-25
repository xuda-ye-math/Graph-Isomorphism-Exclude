module

public import Isomorphism.LogSquared.RecoveryRAM.Projective
public import Isomorphism.LogSquared.Top.Run
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.Split

@[expose] public section

/-! # Coordinate input independent of the ambient table service -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.RecoveryPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.Inflation GI.Faithful.Ordinary
open GI.Bound GI.LogSquared.Feedback GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.Quartic
open scoped IsMulCommutative


open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track Equations VectorRoute
open GI.Vector.Source GI.Position.Batches GI.Tables
open scoped TensorProduct
open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart
set_option maxRecDepth 3500
set_option maxHeartbeats 650000
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule

/-- The chart uses the given faithful numbering. Only the projective image
needs the class bound inherited from the original action. -/
structure ChiefJob where
  d : ℕ
  p : ℕ
  [prime : Fact p.Prime]
  s : ℕ
  P : Type
  [finite : Fintype P]
  [eqP : DecidableEq P]
  N : GI.Vector.Affine.Frame.{0,0,0} p P d
  act : N.G →* Perm s
  view : Affine.Descent.View N act
  D : N.Chief
  main : GI.CFSG
  covers : CoverFacts
  polar : PolarFacts
  size : ℕ
  dimension : N.dimension ≤ size
  slots : slotProduct D ^ LocalBudget.exponent ≤ size ^ sourcePower

attribute [instance] ChiefJob.prime ChiefJob.finite ChiefJob.eqP

namespace ChiefJob
variable (y : ChiefJob)

abbrev row := Elimination.row y.N.coords.tests
abbrev job := Affine.Principal.zeroJob y.N

def localEntries :=
  let _ := y.N.dimension_pos_iff.mp y.D.positive
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  PreSource.entries y.D y.covers y.main y.slots y.dimension
    scalarCoefficient tracePower traceCoefficient_pos
    (PreSource.suppliedRequests y.D y.covers y.main y.polar y.dimension y.slots)

def input (q : y.N.VectorPair) : GI.Tables.Input y.N.G := by
  let _ := y.N.dimension_pos_iff.mp y.D.positive
  exact Physical.table y.D y.covers y.main q y.localEntries

end ChiefJob

end GI.LogSquared.Wide.Wire.RecoveryPlay
end
