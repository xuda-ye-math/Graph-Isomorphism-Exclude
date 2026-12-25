module

public import Isomorphism.LogSquared.RecoveryRAM.Visible
public import GIReduce.LogSquared.Coordinates.LabelCell

@[expose] public section

/-! # The unnumbered solver actually installed at a chief leaf -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.Bound GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track Equations VectorRoute
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.Position.Batches
open scoped TensorProduct
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart
open GI.Vector.Affine.Frame.Coordinate


variable (y : ChiefJob)

scoped instance positive : Nontrivial y.N.V := y.N.dimension_pos_iff.mp y.D.positive

abbrev family := joined y.D y.covers y.main
abbrev positions := Physical.rows y.D y.covers y.main
abbrev Index := Fin (positions y).length
abbrev atRow := Physical.label y.D y.covers y.main

theorem dimension : y.N.dimension ≤ y.size := y.dimension

theorem slots : slotProduct y.D ^ LocalBudget.exponent ≤ y.size ^ sourcePower :=
  y.slots

def solver : GenuineRow.Solver (family y)
    (tableWork y.d y.N.action.weight y.size scalarCoefficient tracePower) := by
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  exact fun a => PreSource.solve y.D y.covers y.main a (slots y) (dimension y)
    scalarCoefficient tracePower traceCoefficient_pos
    (PreSource.suppliedRequests y.D y.covers y.main y.polar (dimension y) (slots y))

abbrev grid (q : y.N.VectorPair) :=
  GenuineRow.ordered (family y) (solver y) (Physical.order y.D y.covers y.main) q

theorem grid_eq (q : y.N.VectorPair) : grid y q = y.input q := rfl

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
