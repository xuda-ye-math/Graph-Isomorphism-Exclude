module

public import Isomorphism.LogSquared.TowerRAM.Cell

@[expose] public section

/-! # Three all-local splits for one orbit pair -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TowerPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Bound GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.RAM.First.Quartic.Inflation GI.LogSquared.Feedback
open GI.LogSquared.Coordinates.Native GI.LogSquared.Wide.Focused
open GI.LogSquared.Affine.Raw (Item)
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open RecoveryPlay
open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart

namespace Cell
variable {t : Setup} (u : Cell t)


def route : ProjectedPlay.Route where
  port := t.port
  p := u.p
  s := u.s
  N := u.M
  x := u.x
  T := u.T
  gens := u.gens
  view := u.view
  split := (OrbitCell.fit u.T u.width).split
  work := Track.Cost.workFee t.j (VectorRoute.vectorWork t.e t.r t.w t.b
    (Top.cost t.e t.r t.w t.b))
  calls := Track.Cost.limit t.j (Equations.topCalls t.r t.w (Hierarchy.exponent t.r t.w 0))
  B := u.pairs
  e := t.e
  v := t.port.work
  t := t.port.calls
  A := OrbitCell.original (M := u.M) (hd := t.hd) t.main t.y t.A t.C t.hw t.hu
    t.fee t.r t.he t.hf t.weak u.T u.width
  fee := t.fee
  simple := u.simple
  n := u.n
  bounds := u.bounds
  within := u.small

abbrev L := RouteData.descent u.route u.positive
abbrev image := RouteData.number u.route u.positive

def link : Link u.route where
  hp := u.positive
  origin := u.origin
  main := t.main
  covers := t.cov
  polar := t.pol
  outer := OrbitCell.tables (N := u.M) (hd := t.hd) t.main t.y t.A t.C
    t.hw t.hu t.fee t.r t.he t.hf t.weak u.T.classBound u.small u.degree
  outerSplit := (OrbitCell.fit (u.M.available u.T.classBound) u.degree).split
  inner := Top.localServe (N := u.L.last.child) t.main t.y t.A t.C t.hw t.hu t.fee t.r t.he
    t.hf t.hr t.hd (u.L.last.group_bound u.T.classBound) u.degree
  innerSplit := (OrbitCell.fit u.image u.degree).split

end Cell

end GI.LogSquared.Wide.Wire.TowerPlay
end
