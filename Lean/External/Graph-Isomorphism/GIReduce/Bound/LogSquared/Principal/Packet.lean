module

public import GIReduce.Bound.LogSquared.Principal.Requests

@[expose] public section

/-!
# Each recursive vector request carries a reached mixed state
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Principal
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}} (go : Respond R e X c w u (Sum.inl y))
    (q : Affine.Raw.Item F hd)

open GI.Abelian.Types GI.Height GI.Faithful.Ordinary.Elementary
attribute [local instance] Task.finiteImage
variable (ha : ¬ q.task.topOnly F)
    (hi : q.Inside (F.partSlice (some false)) F.leftover) (main : GI.CFSG)

variable (ht : F.Exact) (hs : Mixed.Source y.frame F)
open GI.FiniteAlgebra.Transport
structure Packet (R : Frame j) (e : ℕ) (hd : 5 ≤ d) where
  job : Internal d
  frame : Frame job
  exact : frame.Exact
  order : frame.maxLog ≤ R.maxLog
  extent : job.measure ≤ Cost.extent j e ^ 10
  item : Affine.Raw.Item frame hd
  inside : item.Inside (frame.partSlice (some false)) frame.leftover
  live : ¬ item.task.topOnly frame
  question : Question item live
  path : Track.Reaches R e question.state

def packets (R : Frame j) (e : ℕ) (hd : 5 ≤ d) : Tariff.Auxiliary where
  Job := Packet R e hd
  Reply v := v.question.Reply
  Good v := v.question.Good
  label v := v.question.state.label
  mass v := v.question.price
  positive v := v.question.positive

variable (hg : g.measure ≤ Cost.extent j e ^ 10)
    (h : q.task.LinearEdges F q.inside ha (Track.weight d e) y.frame)
    (inc : (packets R e hd).Inclusion X)

def send (t : Question q ha) :
    (Track.family R e X).Port (Sum.inl y) t.Reply t.Good t.price :=
  let v : Packet R e hd :=
    ⟨g,F,ht,hs.order.trans y.reached.localOrder,hg,q,hi,ha,t,.extend y.reached (t.edge h)⟩
  inc.restrict (Track.auxiliary (Sum.inl y)) v t.price le_rfl (t.edge h).step

def ports : q.task.LinearPorts F q.inside ha (Track.family R e X) (Sum.inl y) where
  compare a x z := send q ha hi ht hs hg h inc (.compare a x z)
  probe a := send q ha hi ht hs hg h inc (.probe a)
  preliminary b v hv := send q ha hi ht hs hg h inc (.preliminary b v hv)


end GI.LogSquared.Wide.Principal
end
