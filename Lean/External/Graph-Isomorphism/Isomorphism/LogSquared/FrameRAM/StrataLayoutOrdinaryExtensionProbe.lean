module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryExtension
public import Isomorphism.LogSquared.FrameRAM.PlaneScalarProbe

@[expose] public section

/-! # Compute the inclusion of the old field into its operator extension -/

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

variable {s : Session} (t : Ordinary s)

variable (r : t.Live) (h : t.Central)
abbrev native := t.centralList.plane (t.kernel_field r h)
include r in
theorem nonempty_axis : 0 < t.d.n := by
  let _ := t.positive_space r
  rw [← t.d.length]
  exact Module.finrank_pos

theorem evaluation_agrees (j : Fin t.d.n) (x : t.d.F) :
    (t.native r h).evaluation j ((t.extension r h).embed x) = t.d.evaluation j x := rfl

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
