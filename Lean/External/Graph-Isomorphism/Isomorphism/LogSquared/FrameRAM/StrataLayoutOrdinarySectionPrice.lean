module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinarySection

@[expose] public section

/-! # At a cut, only the two graded pieces and the residual rectangle are charged -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair.Strata

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.First.Affine.Chart
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Node
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.Quartic
open Node.Local Node.Local.Tape GI.RAM.Auxiliary.SingleExponential.Double
open Cascade Cascade.Dual GI.LogSquared.Positions DualAxis FrameTree FrameTree.Levels
open GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
namespace Layout
open GI.RAM.Auxiliary.SingleExponential
open GI.FiniteAlgebra.Dispatch GI.Position.Batches.Mixed
open GI.FiniteAlgebra Module
namespace Ordinary
variable {s : Session} (t : Ordinary s) (u : t.d.Flat)

abbrev gap := t.d.e * (finrank t.d.F (t.x.U.map u.U.mkQ) *
  (finrank t.d.F u.U - finrank t.d.F (t.x.U ⊓ u.U : t.d.sub)))

theorem cut_price (h : t.Stable u) :
    (t.above u h).work + (t.below u h).work + t.gap u ≤ t.work := by
  rw [(t.above u h).charge,(t.below u h).charge,t.charge]
  exact Cut.split_charge t.d.e t.x.U u.U

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
