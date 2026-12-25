module

public import Isomorphism.Quartic.Affine.Entry.Interface
public import Isomorphism.First.Quartic.Projection.Inflation.Affine.Site
public import GIMachine.Quartic.Affine.Entry.Numbered

@[expose] public section

/-!
# Identifying the entry with its ordered affine site

The site has the two canonical copies of the source points, in order.
Consequently its chart packet and its stored reply use exactly the
numbering of the ordinary entry, without a change of base.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Engine

open GI.RAM GI.Faithful GI.Faithful.Ordinary
open GI.RAM.First.Quartic.Inflation.Affine (packet input numbered)
open GI.RAM.First.Quartic.Inflation.Solvable (reply)
open GI.RAM.QuarticProjection.Inflation.Affine (Call)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

namespace EntryData

attribute [local instance] Call.v

variable (x : Sample) {B U : x.Slice} [v : B.VectorLayer U]
    (e : Elementary.Entry (j := x.j) (hd := x.hd) B U)

def siteCall : Call where
  d := x.d
  N := x.t.measure
  t := x.t
  B := B
  U := U
  hb := e.above
  v := v
  j := Elementary.Entry.position x.j x.hd
  a := e.pair
  e := e.site

theorem site_packet : input x.t B U e.above e.site = packet (Jobs.cover e.frame) e.job :=
  (siteCall x e).view.numbered_packet (siteCall x e).x

theorem site_reply (r : e.frame.Clipped) :
    Jobs.vectorReply e.frame r.data = reply (numbered x.t e.pair) r.data :=
  (siteCall x e).view.numbered_reply r.data

end EntryData
end GI.Quartic.Large.Linear.Engine
