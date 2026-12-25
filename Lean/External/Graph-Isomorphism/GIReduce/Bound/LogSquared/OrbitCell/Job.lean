module

public import GIReduce.Bound.LogSquared.OrbitCell.Input

@[expose] public section

/-!
# Solving the actual marked question at each pair of orbits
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

set_option maxHeartbeats 550000 in
include ha hs hwid hg in
def question (D : q.task.OrbitRows F z) :
    Solution (Affine.Marker.job (q.task.gamma F) O r q.task.leaf.simple hn D)
      R (Early.rules e w A C) w u (Cost.workFee j (cellCost e rates w b m))
      (Cost.limit j (cellCount rates w t)) := by
  have ho : Chief.FromCover q.task.leaf.frame (Cost.extent j e ^ 130) := by
    obtain ⟨l,hl,H,h⟩ := Equations.source q
    exact ⟨l,hl.trans (VectorRoute.single hg),H,h⟩
  exact solve (M := node q z hn O r) main y A C hw hu fee rates he hf hr hd L
    (Affine.Marker.job (q.task.gamma F) O r q.task.leaf.simple hn D)
    (Affine.Marker.input (q.task.gamma F) O r q.task.leaf.simple hn)
    (Affine.Marker.input (q.task.gamma F) O r q.task.leaf.simple hn).classBound
    (bounds q ha hs hwid z hn O r hg) le_rfl (local_size q ha hs z hn O r)
    (Affine.Marker.origin (q.task.gamma F) O r q.task.leaf.simple hn ho)
    (frame_simple (q.task.gamma F) O r q.task.leaf.simple hn)
    (frame_positive (q.task.gamma F) O r q.task.leaf.simple hn)
    (input_length (q.task.gamma F) O r q.task.leaf.simple hn)


end GI.LogSquared.Wide.OrbitCell
end
