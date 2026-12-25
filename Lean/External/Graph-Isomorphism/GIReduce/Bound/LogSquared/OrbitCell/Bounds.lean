module

public import GIReduce.Bound.LogSquared.OrbitCell.Width
public import GIReduce.Bound.LogSquared.OrbitCell.Origin
public import GIReduce.Bound.LogSquared.VectorRoute.Costs
public import GIReduce.Bound.LogSquared.OrbitCell.Return

@[expose] public section

/-!
# Polynomial input bounds for a marked orbit cell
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

abbrev node := Affine.Marker.frame (q.task.gamma F) O r q.task.leaf.simple hn

include hs ha hwid in
theorem bounds (hg : g.measure ≤ Cost.extent j e ^ 10) :
    (node q z hn O r).Bounds (Cost.extent j e ^ 130) := by
  have hb := q.task.leaf.size
  have h₀ := VectorRoute.single (hd := hd) hg
  have hw := (domain_size q ha hs hwid z hn O r).trans
    (Nat.le_self_pow (show 6 ≠ 0 by decide) _)
  refine ⟨hb.large.trans h₀,hb.characteristic,(Fintype.card_fin _).le.trans hw,?_,?_,?_⟩
  · rw [node,frame_width]
    exact hb.width.trans (Nat.pow_le_pow_left h₀ _)
  · change (List.finRange (Affine.Marker.width (q.task.gamma F) O r)).length ≤ _
    rwa [List.length_finRange]
  · exact (frame_short (q.task.gamma F) O r q.task.leaf.simple hn).trans
      ((Nat.pow_le_pow_left hw 2).trans_eq (pow_mul _ 6 2).symm)


end GI.LogSquared.Wide.OrbitCell
end
