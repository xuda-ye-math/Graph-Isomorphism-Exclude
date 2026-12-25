module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankLevels
public import Isomorphism.LogSquared.CoordinateRAM.PointMatrixProducts
public import Isomorphism.LogSquared.CoordinateRAM.PointMatrixDirections
public import Isomorphism.LogSquared.FrameRAM.LocalValues

@[expose] public section

/-! # The inherited action at an actual marked position -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq
open scoped GI.LogSquared.Positions.Mixed.Stack

open GI.RAM.ShortRead GI.Position.Equalizer
namespace ProductRead
variable {x : α → PointBoard}

namespace Query
attribute [local instance] base extension
variable {q : α → Query}

open GI.FiniteAlgebra.Transport GI.LogSquared.Positions.Mixed.Passive
open GI.LogSquared.Positions.Mixed.Passive.DualAxis GI.LogSquared.FrameRAM
attribute [local instance] rowBase rowTower

attribute [local instance] Node.restrict GI.LogSquared.FrameRAM.Node.tower Node.coeffAlg Node.coeffTower Node.oppTower

open GI.LogSquared.Positions GI.LogSquared.FrameRAM.Node.Cascade.Dual
open Node.Local PrefixRead

variable (t : Query) (k : Heavy t.a.A t.a.w t.a.u)

def chart : Node.Local.Space where
  G := (t.a.localChart k).G
  F := (t.a.localChart k).F
  V := (t.a.localChart k).I → (t.a.localChart k).F
  act := GI.LogSquared.Positions.Mixed.Chart.linear t.a.D (t.a.A.color k.val)
  labels := (t.a.localChart k).elements
  vectors := (t.a.localChart k).vectors

theorem inheritedMatrix (g : (t.chart k).G) (x : (t.chart k).V) :
    (t.firstRecord.atlas.slots (show t.node.profile.P.I from k)).matrix g x = (t.chart k).act g x := by
  change (t.chart k).act ((g⁻¹)⁻¹) x = _
  rw [inv_inv]

theorem chartImage (g : (t.chart k).G) (v w : (t.chart k).V) :
    (t.chart k).act g v = w ↔
      ModelPlay.actionTest ((t.a.localChart k).matrix g).val v w w .act :=
  funext_iff

theorem chartCount (h : Displayed Γ q)
    (j : ∀ i, Fin (q i).sitesAt.length) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => ((q i).chart ((q i).sitesAt.get (j i))).degree) :=
  GI.RAM.Auxiliary.SingleExponential.Lifts.readFin (n := fun i => (q i).sitesAt.length)
    (w := fun z => ones ((q z.1).a.heavySize ((q z.1).sitesAt.get z.2)))
    h.sizes id id (fun _ _ => rfl) j hj

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
