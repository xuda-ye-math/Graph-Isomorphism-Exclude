module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinarySquare
public import Isomorphism.LogSquared.FrameRAM.PlaneFrameRead

@[expose] public section

/-! # The two computed bases define a scalar packet at exactly the ordinary work -/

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
variable {s : Session} (t : Ordinary s) (h : t.Live) (a : t.Scalar)

include h in
theorem target : t.y.inside.width = t.rank := t.y.inside.dimension.trans h.2.symm

def packet : Cut.Packet t.d.F s.a.next where
  H := s.incl.range
  seeds := s.lifted
  n := t.d.width
  r := t.rank
  pos := h.1
  fit := Stack.rank_le (t.x.chosen t.x.inside.dimension) t.d.basis
  ρ := t.action
  scalar := t.acts a
  x := t.x.frame t.x.inside.dimension
  y := t.y.frame (t.target h)
  hx := t.x.independent _
  hy := t.y.independent _

def column : ColumnFrame where
  a := s.a
  F := t.d.F
  e := t.d.e
  b := t.d.b
  t := t.packet h a

theorem extent : (t.column h a).m = t.work := by
  change finrank (ZMod s.p) t.d.F * (t.rank * t.d.width) = _
  rw [t.charge,t.d.degree,t.d.dimension]

theorem matching : {g : s.incl.range | (t.packet h a).ρ.subspaces.act (t.packet h a).x.range g =
    (t.packet h a).y.range} = (s.back ⁻¹' t.hit : Set s.incl.range) := by
  apply Set.ext
  intro g
  change (t.x.frame t.x.inside.dimension).range.map (t.action.act g).toLinearMap =
    (t.y.frame (t.target h)).range ↔ t.x.U.map (t.ρ.act (s.back g)).toLinearMap = t.y.U
  refine Iff.trans (b := (t.x.U.map t.d.basis.equivFun.toLinearMap).map
      (t.action.act g).toLinearMap = t.y.U.map t.d.basis.equivFun.toLinearMap) ?_ ?_
  · exact iff_of_eq (congrArg₂ Eq (congrArg (Submodule.map (t.action.act g).toLinearMap)
      (t.x.range _)) (t.y.range _))
  exact bySquare (t.ρ.comap s.back) t.d.basis.equivFun g t.x.U t.y.U

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
