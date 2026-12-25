module

public import Isomorphism.LogSquared.RawRAM.Session
public import Isomorphism.First.Quartic.Ordinary.LayerAffine.Section

@[expose] public section

/-! # Exact order of raw leaf visits in one elementary step -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback.RawPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine (Site)
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build
open GI.Faithful.Ordinary GI.Faithful.Ordinary.Elementary GI.RAM.First.Labels
open GI.LogSquared.Affine.Raw (Item Replies)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine (Section)
open GI.Faithful.Layer

variable (r : Section) (z : r.x.sample.t.Pairs)

abbrev send := GI.LogSquared.Affine.Raw.send (U := r.U) r.above r.inside z

theorem absent (h : z.answer = none) :
    send r z = .charge 1 (.done ⟨none,1⟩) := by
  erw [send,GI.LogSquared.Affine.Raw.send,Elementary.step,h]
  rfl

variable (p : GeneratorCoset ((r.x.j.single r.x.hd).Source × (r.x.j.single r.x.hd).Source))
    (agree : (r.x.j.single r.x.hd).agrees r.U p) (f : Replies r.x.F r.x.hd)

def queue (v : Site) :=
  Query.reindex (Reply := Item.Reply) (Item.mk v.B v.U v.inside)
    (v.e.queue (probe v.x.d v.x.hd) (probeCost v.x.d v.x.hd))

theorem present (h : z.answer = some p) :
    send r z = .charge 1 (queue (r.site p agree)) := by
  erw [send,GI.LogSquared.Affine.Raw.send,Elementary.step,h]
  simp only [dite_eq_left agree]
  rfl

theorem visits (h : z.answer = some p) :
    (send r z).requests f =
      (visited (r.site p agree) f).map (item (r.site p agree)) := by
  erw [present r z p agree h,Query.requests,queue,Query.reindex_requests,Entry.trace,List.map_map]
  rfl

theorem restored (h : z.answer = some p) :
    (send r z).run f = (r.site p agree).e.restore (value (r.site p agree) f) := by
  rw [present r z p agree h]
  change (queue (r.site p agree)).run f = _
  erw [queue,Query.reindex_run,Entry.returned]
  rfl

end GI.LogSquared.Feedback.RawPlay
end
