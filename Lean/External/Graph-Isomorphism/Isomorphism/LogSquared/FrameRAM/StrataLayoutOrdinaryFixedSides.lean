module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryAligned

@[expose] public section

/-! # Endpoints coincide and are invariant after restriction -/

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

variable (e : t.Fixed u)
include e

theorem equal_edges :
    t.x.U ⊓ u.U = t.y.U ⊓ u.U ∧ t.x.U ⊔ u.U = t.y.U ⊔ u.U := by
  exact ⟨(t.cover.spaces.act_one _).symm.trans (e 1).1,
    (t.cover.spaces.act_one _).symm.trans (e 1).2⟩

theorem lower : t.cover.Stable (t.x.U ⊓ u.U) :=
  fun g => Eq.trans (e g).1 (t.equal_edges u e).1.symm

theorem upper : t.cover.Stable (t.x.U ⊔ u.U) :=
  fun g => Eq.trans (e g).2 (t.equal_edges u e).2.symm

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
