module

public import Isomorphism.LogSquared.TowerRAM.Upper

@[expose] public section

/-! # The three charged services used by a top-only request -/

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

namespace Upper
variable {t : Setup} (u : Upper t)


abbrev leaf (t : Setup) : VectorRoute.Leaf t.y t.port.c t.w t.u
    (Track.Cost.workFee t.j (Top.cost t.e t.r t.w t.b))
    (Track.Cost.limit t.j (Hierarchy.exponent t.r t.w 0)) :=
  Top.leaf t.main t.y t.A t.C t.hw t.hu t.fee t.r t.he t.hf t.hr t.hd t.cov t.pol

abbrev pairs :=
  VectorRoute.pairs t.main t.y t.A t.C t.hw t.hu t.fee t.r t.he t.hf t.weak t.hd
    (leaf t) u.H u.en u.ht u.hg u.q u.req u.only (u.req.large_top u.ht u.only)

def route : ProjectedPlay.Route where
  port := t.port
  p := _
  s := u.H.degree
  N := u.Z.frame
  x := u.Z.job
  T := u.T
  gens := rfl
  view := u.view
  split := (Equations.head u.T (Early.letters t.R)).split
  work := Track.Cost.workFee t.j (VectorRoute.vectorWork t.e t.r t.w t.b
    (Top.cost t.e t.r t.w t.b))
  calls := Track.Cost.limit t.j (Equations.topCalls t.r t.w (Hierarchy.exponent t.r t.w 0))
  B := u.pairs
  e := t.e
  v := t.port.work
  t := t.port.calls
  A := fun I hi => Equations.imageMatch u.req u.ht u.only t.main t.y u.en t.A t.C
    t.hw t.hu t.fee t.r t.he t.hf I (hi.trans (Equations.rows_fit t.j t.weak))
  fee := t.fee
  simple := u.simple
  n := u.n
  bounds := u.req.size u.ht u.only
  within := u.small

end Upper

end GI.LogSquared.Wide.Wire.TowerPlay
end
