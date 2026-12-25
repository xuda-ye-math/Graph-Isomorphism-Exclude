module

public import Isomorphism.LogSquared.CoordinateRAM.Sheet
public import GIReduce.LogSquared.Coordinates.PhysicalAction

@[expose] public section

/-! # Physical action and compressed shifted entries -/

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

abbrev action := (family y).relabel (atRow y)

abbrev mover (i j : Index y) := Ordered.mover (action y) y.N.gens i j

abbrev fixed (q : y.N.VectorPair) (i : Index y) :=
  GenuineRow.fixed (family y) (solver y) q (atRow y i)

abbrev moved (q : y.N.VectorPair) (i : Index y) (g : y.N.G) :=
  GenuineRow.moved (family y) (solver y) q (atRow y i) g

variable (q : y.N.VectorPair)

theorem action_eq : (grid y q).action = action y :=
  GenuineRow.action (family y) (solver y) (Physical.order y.D y.covers y.main) q
    (atRow y) (Physical.lookup y.D y.covers y.main)

theorem cell (i j : Index y) :
    (grid y q).cell i j = (mover y i j).bind (fun g => (compress y.N (moved y q i g)).data) := by
  refine (GenuineRow.cell (family y) (solver y) (Physical.order y.D y.covers y.main)
    q i j (atRow y i) (Physical.lookup y.D y.covers y.main i)).trans ?_
  exact congrArg (fun a => (Ordered.mover a y.N.gens i j).bind
    (fun g => (compress y.N (moved y q i g)).data)) (action_eq y q)

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
