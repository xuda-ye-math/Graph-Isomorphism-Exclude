module

public import Isomorphism.First.Quartic.Ordinary.LayerAffine.Data
public import Isomorphism.First.Quartic.Ordinary.Layers.Engine

@[expose] public section

/-!
# Opening a single elementary call

Relabeling a queued task and substituting its classified route gives
the same ordered requests as substituting the relabeled leaf plans.
The return shifts the clipped affine answer back to the pair.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine

open GI.RAM GI.Faithful GI.Faithful.Layer GI.Faithful.Ordinary
open GI.Faithful.Ordinary.Elementary
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {k b : ℕ}

namespace Site

variable (v : Site) (A : Solver k) (ha : Priced A b) (f : Answers v.x k)

def core : Elementary.Call.Tree v.x.F v.x.hd k (v.x.j.single v.x.hd).Pairs :=
  Query.reindex (Reply := Elementary.Call.Reply) (Elementary.Call.mk v.B v.U v.inside)
    ((v.e.queue (A v.x.d v.x.hd) (ha v.x.d v.x.hd)).substitute (Task.route v.x.F v.x.ht))

def service : Service v.x.F v.B v.U k := fun q => f ⟨v.B,v.U,v.inside,q⟩

theorem same :
    Query.induced v.leaf f =
      fun q => Query.induced (Task.route v.x.F v.x.ht) (v.service f) ⟨v.e,q⟩ := by
  funext q
  rw [Query.induced,leaf,Query.reindex_run]
  rfl

theorem trace :
    (v.core A ha).requests f = (v.plan A ha).requests f := by
  erw [core,Query.reindex_requests,Query.requests_substitute,Entry.trace,
    List.flatMap_map,List.map_flatMap,plan,Query.requests_substitute,v.same f]
  simp only [leaf,Query.reindex_requests]
  rfl

theorem returned :
    (v.core A ha).run f = v.e.restore ((v.plan A ha).run f) := by
  erw [core,Query.reindex_run,Query.run_substitute,Entry.returned,
    plan,Query.run_substitute,v.same f]
  rfl

end Site

structure Section where
  x : Input
  B : Slice (x.j.single x.hd).J
  U : Slice (x.j.single x.hd).J
  [vector : B.VectorLayer U]
  above : x.j.cover.denominator ≤ B.group
  inside : U.group ≤ x.F.kernel

attribute [instance] Section.vector

namespace Section

variable (r : Section) (A : Solver k) (ha : Priced A b) (z : (r.x.j.single r.x.hd).Pairs)

def send := Elementary.Call.send (U := r.U) r.x.ht r.above r.inside
  (A r.x.d r.x.hd) (ha r.x.d r.x.hd) z

theorem absent (h : z.answer = none) : r.send A ha z = .charge 1 (.done ⟨none,1⟩) := by
  erw [send,Elementary.Call.send,dispatch,Elementary.step,h]
  rfl

variable (p : GeneratorCoset ((r.x.j.single r.x.hd).Source × (r.x.j.single r.x.hd).Source))
  (agree : (r.x.j.single r.x.hd).agrees r.U p)

def site : Site := ⟨r.x,r.B,r.U,r.inside,Entry.make r.above p agree⟩

theorem present (h : z.answer = some p) :
    r.send A ha z = .charge 1 ((r.site p agree).core A ha) := by
  erw [send,Elementary.Call.send,dispatch,Elementary.step,h]
  simp only [dite_eq_left agree]
  rfl

end Section
end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine
