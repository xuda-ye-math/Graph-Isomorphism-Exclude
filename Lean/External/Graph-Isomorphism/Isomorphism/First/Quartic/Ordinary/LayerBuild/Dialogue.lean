module

public import Isomorphism.First.Quartic.Ordinary.LayerBuild.Stream
public import Isomorphism.First.Quartic.Ordinary.LayerBuild.Header
public import Isomorphism.First.Quartic.Ordinary.LayerAffine.Section

@[expose] public section

/-!
# The ordinary dialogue as a single stream

A leaf sees exactly the portion of the answer tape contributed by its
ordinary requests. Reindexing does not change either their order or
their replies. Thus correctness at a leaf needs only the good answers
to questions actually asked by the parent.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build

open GI.RAM GI.RAM.Formula GI.RAM.First.Labels
open GI.Faithful GI.Faithful.Ordinary GI.Quartic.Large.Linear
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {k b : ℕ} (v : Site) (f : Answers v.x k)
    (pre rem : List (Job v.x k)) (tail : Bits)

def dialogue : Stream.{1} k where
  r := initial v (tape v.x f pre ++ tail)
  Q := Job v.x k
  ask q := (Jobs.affinePacket v.x.m q).input
  ack q := Driver.frame ((Jobs.affinePacket v.x.m q).reply (f q))
  f := Query.induced v.leaf f
  path q := (v.leaf q).requests f
  pre := pre
  rem := rem
  tail := tail

theorem leaf_good (q : Route.Leaf v k)
    (h : Good v.x f ((v.leaf q).requests f)) :
    q.Good (Query.induced v.leaf f q) := by
  rw [Query.induced,Site.leaf,Query.reindex_run]
  apply Elementary.Task.route_good
  intro a ha
  apply h ⟨v.B,v.U,v.inside,a⟩
  rw [Site.leaf,Query.reindex_requests]
  exact List.mem_map_of_mem ha

variable (A : Solver k) (ha : Priced A b)

private theorem request_path :
    ((v.plan A ha).requests f) =
      ((v.e.plan (A v.x.d v.x.hd) (ha v.x.d v.x.hd)).tree.requests
        (Query.induced v.leaf f)).flatMap (fun q => (v.leaf q).requests f) :=
  Query.requests_substitute _ _ _

theorem visited (h : Good v.x f ((v.plan A ha).requests f)) (q : Route.Leaf v k)
    (hq : q ∈ (v.e.plan (A v.x.d v.x.hd) (ha v.x.d v.x.hd)).tree.requests
      (Query.induced v.leaf f)) :
    Good v.x f ((v.leaf q).requests f) := by
  intro a hq'
  apply h
  rw [request_path]
  exact List.mem_flatMap.mpr ⟨q,hq,hq'⟩

theorem valid (good : Good v.x f ((v.plan A ha).requests f))
    (split : pre ++ rem = ((v.plan A ha).requests f)) (stop : rem ≠ [] → tail = []) :
    (dialogue v f pre rem tail).Valid A ha (AtLeaf.instruction k) := by
  refine ⟨?_,?_,split.trans (request_path v f A ha),stop,rfl⟩
  · intro q hq
    exact leaf_good v f q (visited v f A ha good q hq)
  · intro q hq pts l r t eq done
    let z : AtLeaf k := ⟨v,q,f,l,r,t,pts,visited v f A ha good q hq,eq,done⟩
    refine ⟨z,rfl,?_⟩
    change (dialogue v f pre rem tail).next
      (reply q.frame (Query.induced v.leaf f q)) t r =
        event (Driver.frame (Route.result v q f) ++ t) (questions v.x r)
    cases r with
    | nil => rw [Driver.frame_word]; rfl
    | cons => rfl

theorem result :
    (dialogue v f pre rem tail).result A ha =
      event (Driver.frame (v.result A ha f) ++ tail) (questions v.x rem) := by
  rw [Site.result,Site.plan,Query.run_substitute]
  cases rem with
  | nil => rw [Driver.frame_word]; rfl
  | cons => rfl

end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build
