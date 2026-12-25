module

public import GIReduce.Bound.LogSquared.Active.Packet

@[expose] public section

/-!
# Addresses in the mixed recursive family and the two interval tests
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Active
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

variable (hs : Mixed.Source y.frame F) (ht : F.Exact)
    (hg : g.measure ≤ Cost.extent j e ^ 10) (he : ShortClass.degreePower+1 ≤ e)
    (inc : (packets R e hd).Inclusion X)
open GI.Abelian.Preliminary GI.Vector.Affine
variable (z : q.task.leaf.job.Seed)
    (hn : ¬ Principal q.task.leaf.frame.action q.task.leaf.job.f)
variable (r : Mark q z)

def send : Ports q z hn r y X := by
  intro a h
  let v : Packet R e hd :=
    ⟨g,F,ht,hg,q,hi,ha,z,hn,r,a,h,reached q ha hi main z hn hs he r ht⟩
  exact inc.restrict (Track.auxiliary (Sum.inl y)) v (q.task.orbitMass F z) le_rfl
    (orbitStep q ha hi main z hn hs)

def test : Decidable (q.Inside (F.partSlice (some false)) F.leftover) :=
  decidable_of_iff _ (and_congr
    ((F.partSlice (some false)).included_iff q.lower)
    (q.upper.included_iff F.leftover))

def guarded (fee : ℕ)
    (next : q.Inside (F.partSlice (some false)) F.leftover → Equations.Result go q work calls) :
    Equations.Result go q (fee+work) calls :=
  letI := test q
  if h : q.Inside (F.partSlice (some false)) F.leftover then
    (next h).charge fee
  else
    Fragment.terminal go (.charge fee (.done none))
      (fun _ hh => (h hh).elim)
      (fun _ _ => by rw [Query.localCost,Query.localCost,Nat.add_zero]; exact Nat.le_add_right _ _)
      (fun _ _ => Nat.zero_le _)


end GI.LogSquared.Wide.Active
end
