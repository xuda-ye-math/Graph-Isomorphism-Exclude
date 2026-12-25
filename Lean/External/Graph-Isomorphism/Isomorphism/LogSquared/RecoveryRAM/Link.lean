module

public import Isomorphism.LogSquared.RecoveryRAM.Recover
public import Isomorphism.LogSquared.RecoveryRAM.Machine

@[expose] public section

/-! # Linking both table services to the chief descent of the projected job -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.RecoveryPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}


open GI.RAM.First.Quartic.Inflation
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful.Ordinary GI.LogSquared.Feedback
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open GI.Bound GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open GI.RAM.Quartic
open ProjectedPlay
open GI.RAM.First.Quartic.Inflation.Affine.Induced

open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart

namespace RouteData

abbrev descent (z : ProjectedPlay.Route) (hp : 0 < z.N.dimension) :=
  GI.Vector.Affine.Frame.Chief.descend z.N z.simple hp

abbrev number (z : ProjectedPlay.Route) (hp : 0 < z.N.dimension) :=
  (descent z hp).last.child.available ((descent z hp).last.group_bound z.T.classBound)

end RouteData

open RouteData

structure Link (z : ProjectedPlay.Route) where
  hp : 0 < z.N.dimension
  origin : Chief.FromCover z.N z.n
  main : GI.CFSG
  covers : CoverFacts
  polar : PolarFacts
  outer : Equations.Service (z.N.available z.T.classBound) z.port.F z.port.c
    z.port.w z.port.u (z.n^12) z.v z.t
  outerSplit : Table.Local.Split (z.N.available z.T.classBound)
  inner : Equations.Service (N := (descent z hp).last.child) (number z hp) z.port.F z.port.c
    z.port.w z.port.u (Top.capacity z.port.j z.e) z.v z.t
  innerSplit : Table.Local.Split (number z hp)

namespace Link
variable {z : ProjectedPlay.Route} (a : Link z)

abbrev L := descent z a.hp

def leaf : ServiceJob where
  port := z.port
  p := z.p
  s := z.s
  P := Fin z.s
  N := a.L.last.child
  act := z.T.action.comp a.L.last.embed
  view := z.view.child a.L.last
  hg := a.L.last.group_bound z.T.classBound
  e := z.e
  n := z.n
  hb := a.L.last.bounds z.bounds
  hn := z.within
  origin := Central.source a.L.last a.origin
  D := a.L.series
  settled := GI.Vector.Affine.Frame.Chief.last_search z.simple a.hp
  main := a.main
  covers := a.covers
  polar := a.polar
  v := z.v
  t := z.t
  A := a.inner
  split := a.innerSplit
  fee := z.fee

end Link

end GI.LogSquared.Wide.Wire.RecoveryPlay
end
