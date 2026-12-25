module

public import GIReduce.Bound.LogSquared.OrbitCell.Job

@[expose] public section

/-!
# One paid return per cell of the actual orbit matrix
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.OrbitCell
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

open Focused GI.LogSquared.Affine.Marker
variable (hs : Mixed.Source y.frame F) (hwid : ShortClass.degreePower+1 ≤ e)
    (z : q.task.leaf.job.Seed)
    (hn : ¬ GI.Vector.Affine.Principal q.task.leaf.frame.action q.task.leaf.job.f)
    (O : q.task.OrbitRows F z) (r : Affine.Marker z (z.orbitRep (q.task.gamma F) O))

open Equations
variable (hg : g.measure ≤ Cost.extent j e ^ 10)
    (A C : Monomial) (hw : Early.required e ≤ w) (hu : Early.sources e w ≤ u)
    (fee : ℕ) (rates : Tables.Rates) (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (hf : fee ≤ Cost.workFee j b) (hr : tablePower e ≤ w)
    {t : ℕ}
    (L : OrbitCell.Leaf y (Early.rules e w A C) w u (Cost.workFee j m) (Cost.limit j t))

def paid (e : ℕ) (rates : Tables.Rates) (w b m : ℕ) :=
  branches b (cellCost e rates w b m)

set_option maxHeartbeats 650000 in
include ha hs hwid hg in
def fill :
    Active.Cells q z R (Early.rules e w A C) w u (Cost.workFee j (paid e rates w b m))
      (Cost.limit j (cellCount rates w t)) := by
  let pick := fun i : q.task.OrbitRows F z => Affine.select z (z.orbitRep (q.task.gamma F) i) main
  let Q := fun i D => (question q ha main hs hwid z hn i (pick i) hg A C hw hu fee rates
    he hf hr L D).charge fee
  refine ⟨fun i D => .charge fee (back (q.task.gamma F) i (pick i) q.task.leaf.simple hn D (Q i D)),?_,?_⟩
  · intro i D f h
    rw [Query.run]
    unfold Checks at h
    rw [Query.requests] at h
    exact back_exact (q.task.gamma F) i (pick i) q.task.leaf.simple hn D (Q i D) f h
  · intro i D f
    rw [Query.localCost,Query.requests]
    have h := back_cost (q.task.gamma F) i (pick i) q.task.leaf.simple hn D (Q i D) f
    exact ⟨(Nat.add_le_add_left h.1 fee).trans (overhead fee hf _),h.2⟩


end GI.LogSquared.Wide.OrbitCell
end
